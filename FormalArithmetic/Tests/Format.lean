import FormalArithmetic.Float.Format

open FormalArithmetic.Float

private def tinyImplicit : Format := ⟨false, 2, 2, by decide, by decide⟩
private def tinyExplicit : Format := ⟨true, 2, 2, by decide, by decide⟩

#guard (List.range 16).all (fun w =>
  let x := BitVec.ofNat tinyImplicit.width w
  packFields (unpackFields (f := tinyImplicit) x) == x)
#guard (List.range 32).all (fun w =>
  let x := BitVec.ofNat tinyExplicit.width w
  let f := unpackFields (f := tinyExplicit) x
  packFields f == x && decodeFinite (canonicalize f) == decodeFinite f)

#guard decodeFinite (unpackFields (f := halfFormat) 0x3c00) == some (false, 1)
#guard decodeFinite (unpackFields (f := halfFormat) 0x8000) == some (true, 0)
#guard decodeFinite (unpackFields (f := singleFormat) 0xc0000000) == some (true, -2)
#guard decodeFinite (unpackFields (f := doubleFormat) 0x3ff8000000000000) == some (false, 3 / 2)
#guard decodeFinite (unpackFields (f := extendedFormat) 0x3fff8000000000000000) == some (false, 1)
#guard decide (classify (unpackFields (f := extendedFormat) 0x00008000000000000000) = .pseudoDenormal)
#guard decide (classify (unpackFields (f := extendedFormat) 0x7fff0000000000000001) = .unsupported)
#guard decide (classify (unpackFields (f := extendedFormat) (indefiniteNaN extendedFormat)) = .quietNaN)
#guard indefiniteNaN singleFormat == 0x7fc00000
#guard indefiniteNaN extendedFormat == 0x7fffc000000000000000
#guard (encodeFinite halfFormat false (-2)).map packFields == some 0xc000
#guard (encodeFinite halfFormat false ((2 : Rat) ^ (-24 : Int))).map packFields == some 0x0001
#guard (encodeFinite halfFormat false (1 / 3)).isNone

private def roundTripAll (f : Format) : Bool :=
  (List.range (2 ^ f.width)).all fun n =>
    let original := unpackFields (f := f) (BitVec.ofNat f.width n)
    match decodeFinite original with
    | none => true
    | some (sign, value) =>
      (encodeFinite f sign value).map packFields == some (packFields (canonicalize original))

#guard roundTripAll tinyImplicit
#guard roundTripAll tinyExplicit
