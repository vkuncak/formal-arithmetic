# Chapter 17 register proof notes

The binary64 adder proof starts from a prepared transaction and follows the data across two enabled edges. Its hardest comparison is far subtraction, where doubling both significands can change the packet's retained low bit. [Lean register model](../FormalArithmetic/Datapath/AddSchedule17.lean) · [RAC register fields](https://raw.githubusercontent.com/acl2/acl2/master/books/projects/arm/second/fadd64/fadd64.pc)

- Keep both raw 11-bit exponent fields alongside the magnitude-ordered
  significands. The near selector uses the raw fields. Compute the actual
  right shift using effective exponents with zero treated as one. A raw
  exponent gap of two with a subnormal lower operand therefore selects
  far subtraction with a one-bit shift.
- The seven-bit shift control retains the original distance below 128.
  At larger distances its high group forces the decoded control to at
  least 112. `BitVec.ushiftRight_eq_zero` shows both values clear a
  108-bit operand, so the same test reports any discarded nonzero bit.
- Far subtraction uses a finer unit than the arithmetic packet. The
  two padded significands are doubled before shifting, and the larger
  exponent decreases by one. The carry-in repair rounds the resulting
  coefficient down if a nonzero fraction is discarded. Its coefficient
  can differ from twice the arithmetic packet’s coefficient. Both packets
  enclose the same exact value on their respective grids. This gives a
  common arithmetic reference for comparing their encoded results.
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
