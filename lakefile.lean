import Lake
open Lake DSL

package formal_arithmetic where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`warningAsError, true⟩]

@[default_target]
lean_lib FormalArithmetic

@[default_target]
lean_lib FormalArithmeticTests where
  roots := #[`FormalArithmetic.Tests]
