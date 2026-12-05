import Lean
import FormalArithmetic
import FormalArithmetic.Tests

/-!
# Arithmetic declaration audit

Load the compiled library and regression modules, then run Lean's transitive
axiom collector. The JSON inventory contains source-written, public mathematical
declarations. Private helpers still contribute to any use site's axiom closure.
The source audit requires the compiled module and declaration inventories to
match the corresponding Lean files.
-/

namespace FormalArithmetic.Audit

open Lean Elab Command

private def allowedAxioms : Array Name :=
  #[`propext, `Classical.choice, `Quot.sound]

private def isProjectModule (name : Name) : Bool :=
  (`FormalArithmetic).isPrefixOf name

private def isTestModule (name : Name) : Bool :=
  (`FormalArithmetic.Tests).isPrefixOf name

private def isBundledModule (name : Name) : Bool :=
  #[`Init, `Lean, `Std].any (·.isPrefixOf name)

private def hasGeneratedSegment : Name → Bool
  | .anonymous => false
  | name@(.str parent segment) =>
      name.isInternalDetail || Lean.Meta.isEqnLikeSuffix segment || hasGeneratedSegment parent
  | .num _ _ => true

private def belongsToInstance (env : Environment) : Name → Bool
  | .anonymous => false
  | name@(.str parent _) | name@(.num parent _) =>
    Meta.isInstanceCore env name || belongsToInstance env parent

private def declarationKind : ConstantInfo → Option String
  | .defnInfo _ => some "definition"
  | .thmInfo _ => some "theorem"
  | .inductInfo _ => some "inductive"
  | .opaqueInfo _ => some "opaque"
  | _ => none

elab "#audit_arithmetic " output:str : command => do
  let env := (← getEnv).setExporting false
  let modules := env.allImportedModuleNames
  for name in modules do
    unless isProjectModule name || isBundledModule name do
      throwError "Unexpected imported module {name}"
  let mut entries : Array (Name × Json) := #[]
  let mut allAxioms : NameSet := {}
  for (name, info) in env.constants.toList do
    let some moduleIndex := env.getModuleIdxFor? name | continue
    let moduleName := modules[moduleIndex]!
    unless isProjectModule moduleName do
      continue
    if info.isAxiom then
      throwError "Project module {moduleName} introduced axiom {name}"
    unless (← findDeclarationRangesCore? name).isSome do
      continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial source declaration {name}"
    let some kind := declarationKind info | continue
    if hasGeneratedSegment name ||
        isAuxRecursor env name || isNoConfusion env name ||
        (env.getProjectionFnInfo? name).isSome then
      continue
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowedAxioms.contains axiomName do
        throwError "{name} depends on unapproved axiom {axiomName}"
    -- Syntax declarations can have source ranges and docstrings. Keep
    -- checking their axioms while reserving the reader for mathematical terms.
    if info.type.isConstOf ``Lean.ParserDescr || info.type.isConstOf ``Lean.TrailingParserDescr then
      continue
    if isPrivateName name || isTestModule moduleName then
      continue
    let doc ← liftIO <| findDocString? env name
    unless doc.any (fun s => !s.trimAscii.toString.isEmpty) do
      -- `deriving` can give instance methods a source range. They still
      -- pass the axiom checks above. The source audit matches written instances.
      if belongsToInstance env name then
        continue
      throwError "Public mathematical declaration lacks documentation: {name}"
    for axiomName in axioms do
      allAxioms := allAxioms.insert axiomName
    entries := entries.push (name, Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson moduleName.toString),
      ("kind", toJson kind),
      ("kernel_axioms", toJson (axioms.map Name.toString))])
  if entries.isEmpty then
    throwError "No public mathematical declarations were loaded"
  let sortedEntries := entries.qsort (fun a b => Name.lt a.1 b.1)
  let report := Json.mkObj [
    ("compiled_audit_status", toJson "passed"),
    ("method", toJson "Lean.collectAxioms on source-located declarations of the compiled project"),
    ("project_modules", toJson ((modules.filter isProjectModule).qsort Name.lt |>.map Name.toString)),
    ("declaration_count", toJson entries.size),
    ("declarations", toJson (sortedEntries.map Prod.snd)),
    ("allowed_kernel_axioms", toJson (allowedAxioms.map Name.toString)),
    ("kernel_axioms", toJson (allAxioms.toArray.qsort Name.lt |>.map Name.toString))]
  liftIO <| IO.FS.writeFile output.getString (report.pretty ++ "\n")
  logInfo m!"Audited {entries.size} public mathematical declarations"

#audit_arithmetic "verification/compiled-audit-report.json"

end FormalArithmetic.Audit
