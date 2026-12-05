# Square-root datapath proof notes

A square-root digit changes both the partial root and its residual. The proof therefore needs a relation between those words at each observed edge. The RAC loop counts single digit decisions. The Lean model exposes each decision and groups them into clock observations after setup. [Lean traces](../FormalArithmetic/Datapath/SquareRootTrace.lean) · [RAC square-root model](https://raw.githubusercontent.com/acl2/acl2/master/books/projects/arm/second/fsqrt4/fsqrt4.pc)

- For the seven-bit selector, first verify the eight-bit sum on two
  nine-bit prefixes. Four cases on their low bits suffice. Interpreting
  a high slice as a signed division is easiest via balanced remainders,
  kept separate from the word addition.
- Split both 59-bit rows into quotient and remainder at bit 50 with
  `Int.mul_ediv_add_emod`. Use `Int.bmod_add_bdiv` on the high-row difference
  to express the narrow and wide signed differences with the same modular
  term. After expanding the balanced remainder, `omega` handles the fixed
  powers and the bound that excludes the wrap boundary.
- The approximate digit selector gives strict misses and accepts hits
  within one comparison unit. Update the lower edge of each startup box
  only on a hit. The finite interval certificate remains checkable with
  `decide +kernel`. After the third decision the saved row envelope
  persists under any estimate satisfying those comparisons.
- Keep the active remainder slice in its actual format width, 17, 30 or
  59 bits. The positive-digit correction enters at its least significant
  bit. Append the fixed low zeros when presenting the estimate wires.
  Ordinary `BitVec` ring simplification proves the compressor identity at
  every width. Signed decoding is a separate step after the residual bound
  shows the wrapped correction is representable.
- At the end of iteration, the two adjacent integer root prefixes have
  strict squared bounds. The residual sign picks the prefix below the
  Chapter 7 root reference. Exact comparison on the guard grid proves
  both integer truncation and sticky-bit equality. This also compares
  two root-reference precisions without expanding either trial-root computation.
- Normalize raw inputs by proving that the decoded coefficient is
  dyadic and has at most the format's significand width. The resulting
  normalized coefficient is exact, so the executable floor discards no
  bits. The architectural decoder and format encoder handle the raw words.
  The top-level theorem covers zero, infinity, negative operands, NaN
  priority, FZ and DN via the shared Arm dispatch.
- The state-machine proof compares whole-word results. The normalization
  computes an exact coefficient, the setup computes its digit at an exact
  comparison, and the final rounding increments the modeled prefix.
  The RAC source's specialized power-of-two path, predictive output
  exponent and early increment generation are implementation refinements.
