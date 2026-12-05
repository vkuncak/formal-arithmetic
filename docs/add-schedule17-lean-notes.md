# Chapter 17 register proof notes

The source for the register fields is the
[RAC binary64 adder](https://raw.githubusercontent.com/acl2/acl2/master/books/projects/arm/second/fadd64/fadd64.pc).

- Keep both raw 11-bit exponent fields alongside the magnitude-ordered
  significands. The near selector uses the raw fields. Compute the actual
  right shift using effective exponents with zero treated as one. A raw
  exponent gap of two with a subnormal lower operand therefore selects
  far subtraction with a one-bit shift.
- The seven-bit shift control retains the original distance below 128.
  At larger distances its high group forces the decoded control to at
  least 112. `BitVec.ushiftRight_eq_zero` shows both values clear a
  108-bit operand, so the same test reports any discarded nonzero bit.
- Far subtraction is a refinement of the earlier numerical packet:
  double the two padded significands before shifting, then subtract one
  from the larger exponent. The carry-in repair rounds the resulting
  coefficient down if a nonzero fraction is discarded. Its coefficient
  may differ from twice the earlier coefficient. Both packet intervals
  still enclose the exact value on their respective grids. Compare the
  encoded result using the common exact arithmetic, not the stored words.
- The two simultaneous rounding masks inspect 53 and 54 as guard positions.
  `BitVec.getLsbD_shiftLeft` moves the bit reads across the normalizing
  shift. For sticky, use `Nat.mod_mod_of_dvd` to discard the word's outer
  modulus and factor the remaining `2^shift` using
  `Nat.mul_mod_mul_right`. The same proof works when the shift moves
  all low bits beyond a mask.
- Model special and numerical first-edge registers with distinct
  constructors. Then numerical rounding enable follows from the tag
  and the two-edge special forwarding proof reduces directly. The
  common retirement latency is an interface choice because the RAC
  special branch returns early and does not expose a separate clock.
- The model observes shifted sum, exponent and both rounding controls,
  and computes the two rounded prefix candidates. Retirement uses the
  shared Arm round-and-encode policy applied to the decoded packet.
  The theorem gives the data and accumulated status at the second
  enabled edge. Individual exponent/format mux gates of the RAC
  final-result path are a separate refinement.
