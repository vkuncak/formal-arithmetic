# Sequential circuit formalization for Chapters 12–22

Build a small RAC-inspired language in Lean, then use it to describe and verify selected word-level circuits from the remaining chapters. Start with Chapter 15 so the reader can learn the modeling notation before meeting the larger designs. Use a serial adder and an SRT digit loop from Chapters 8 and 10 to check that the model supports both exact arithmetic and a useful approximation invariant. The executable mathematics and proved statements from Chapters 1–11 are the reference for these models. [Monograph](https://doi.org/10.1007/978-3-030-87181-9) · [Chapters 1–11 plan](formalization-plan.md) · [Coverage ledger](../book/progress.json)

## Chapter 15 first

### The language and the circuit

- **Typed syntax trees.** Start with Lean inductive types for flags, fixed-width words, typed references, and expressions. Use a finite layout for inputs, registers, and local bindings. Include literals, reads, local bindings, bitwise operations, add and subtract, shifts, slices, concatenation, signed and unsigned comparisons, and a conditional. Give widening, narrowing, and sign extension explicit constructors. Add word multiplication and finite constant tables when a pilot needs them. Keep each table address either bounded by construction or paired with defined out-of-range behavior and a proof that legal runs stay in range.
- **Clocked state.** Give each machine a finite set of control phases, an explicit initial state, and a next-value expression for each register. A local binding supplies a combinational value within the current phase. A register read sees the state at the start of the tick, and all next values commit together. A register with no enabled update holds its value. A condition selects a value or phase in the same tick. An iterative circuit repeats a phase with a counter and a termination test. A separate, statically bounded expansion can describe replicated combinational wiring such as a fixed prefix stage.
- **Word-level lowering.** Map the syntax trees to a finite graph of named word operations, input ports, register outputs, and next-state drivers. Keep the combinational graph acyclic and use registers for feedback. Share the wire produced by a local binding. Give the graph its own evaluator and prove that it agrees with the syntax evaluator on expressions, next registers, and next control phase. This gives a structurally inspectable circuit and a semantics-preserving mapping that can be tested independently. Chapter 8's [gate expressions](../FormalArithmetic/Add/Circuit.lean) and [shared netlists](../FormalArithmetic/Add/CircuitNetlist.lean) are a precedent for this proof structure.
- **C-like notation.** Use named temporaries, familiar operators, braces, and explicit next-register assignments where a small scoped Lean syntax can express them cleanly. Start with constructors and add notation that elaborates to those same trees. Compare the elaborated trees in tests. A possible swap example is `tick { next x = y; next y = x; }`. The two right-hand sides see the old registers, so the example distinguishes clocked writes from local bindings. Width and signedness stay visible in the typed expressions. RAC §15.4 uses exact register arithmetic before assignment truncation. Represent that behavior where needed by widening intermediate wires and making the truncation explicit. A standalone RAC-compatible parser, broad C++ syntax, and RTL export can wait for a separate pass. [Chapter 15](https://doi.org/10.1007/978-3-030-87181-9_15)

### Results and proof obligations

For a fixed machine and a legal input sequence, let `stateAt 0` be its initialized state. Tick `t` samples input `t`, evaluates next values, and commits `stateAt (t + 1)`. Define `resultAt t := observe (stateAt t)` for **every** state, including initialization and the final state. The observation exposes the phase, completed work, and the registered fields needed for the theorem. A completion flag distinguishes an intermediate value from a committed instruction result.

Use an explicit start or load step to latch operands for multicycle examples. Count acceptance at the state just after that commit. Specify which inputs may vary after acceptance and how the result holds on completion. Keep the clock index `t` distinct from the mathematical iteration `j`. Initialization, idle or hold phases, early exits, and circuits that process several digits per clock all make that distinction useful. For a grouped clock, prove which digit steps it implements and where the clock-edge observation lies in the digit trace.

Each circuit gets three checks.

1. **Representation and lowering.** Prove that lowered expressions produce the intended word operations and that lowering preserves initialization, steps, and observations. Show that widths and addresses are valid for the stated domain. Give bounds for widened intermediates and stored results, or prove the required equality modulo the word width before decoding.
2. **Inductive arithmetic invariant.** Define a decoder from machine registers and the phase or iteration count to the mathematical state. Establish the invariant on initialization and prove preservation by each reachable transition. State it for `resultAt t` at every allowed observation. Use existing `Nat`, `Int`, and `Rat` mathematics in decoders and specifications, and finite words in the datapath.
3. **Progress and final result.** Prove a bound on reaching completion after acceptance. At the first completed state, derive the final value, output encoding, and flags where applicable. Prove the hold behavior separately. Use an independently defined reference function for the final equality.

For example, the trace proof will have the following shape. These names describe the interfaces to be implemented.

```text
lower_resultAt P stream t
  resultAt (lower P) stream t = sourceResultAt P stream t

invariant_at M stream t
  LegalTrace M stream t → Inv (decode (stateAt M stream t))

finish M stream acceptedAt
  LegalOperation M stream acceptedAt →
    ∃ k ≤ latencyBound M,
      firstDone M stream acceptedAt (acceptedAt + k) ∧
      outputAt M stream (acceptedAt + k) = spec (acceptedInputs M stream acceptedAt)
```

An instruction's output contract can include a destination write enable, result bits, and status bits. The intermediate invariant can refer to a richer observation, such as two redundant remainder words and a partial quotient.

The schedule is part of the Lean model. When a source chapter describes a particular grouping of digits or a variable-latency path, give a correspondence theorem before attributing that schedule to the modeled circuit. An arithmetic refinement theorem establishes the stated behavior of the Lean circuit under its interface assumptions.

## Two bridges to the existing proofs

### Bit-serial adder

Latch two words of width $w$ and an input carry. Store the number $j$ of processed columns, the partial sum $S_j$, and the carry $c_j$. Size the counter to represent the endpoint $w$. Use one full-adder cell per tick and write its sum bit at position $j$. Begin with positive $w$, so choosing a current column is meaningful. Prove at every processed prefix that

$$
(x\bmod 2^j)+(y\bmod 2^j)+[c_{\mathrm{in}}]
= S_j+2^j[c_j],\qquad 0\le S_j<2^j.
$$

Here $x$ and $y$ are the unsigned values of the latched words, and brackets convert a bit to 0 or 1. The case $j=0$ gives the empty sum and the latched input carry. The case $j=w$ gives the sum word and final carry of Chapter 8's `addCarry` via `fullAdder_correct` and `addCarry_correct`. For $11_2+01_2$ with an input carry of zero, the two processed prefixes each store a zero sum with a carry of one. The final carry has weight 4. This is a small circuit with genuine feedback and a result to explain at each tick. [Chapter 8 ripple carry](../FormalArithmetic/Add/Ripple.lean)

### Bounded radix-4 SRT loop

Begin with already prescaled positive dyadic inputs $0<x<2d$ and $63/64\le d\le9/8$. A first small instance can fix $d=1$. Store $D=2^F d$, signed $S_j=2^F R_j$, and signed digit accumulator $P_j$. Choose $F\ge5$ with enough fractional bits to represent $d$ and $x/4$ exactly. Store $P_0=0$ and $R_0=x/4$. One digit tick computes the signed estimate $\lfloor32S_j/2^F\rfloor$, selects $k_j$ from the four verified thresholds, and updates $S_{j+1}=4S_j-k_jD$ and $P_{j+1}=4P_j+k_j$ together. Select the small multiples with shifts and a multiplexer. An arithmetic right shift by $F-5$ computes this estimate and therefore floors even when the remainder is negative.

For a configured maximum of $N$ digits, size the accumulator and remainder from explicit bounds. For instance $|P_j|\le 2(4^j-1)/3$ follows from $|k_j|\le2$. Widen the remainder update before proving that its result fits the stored register. In the proof, decode

$$
u_j=4(1/4)^j,\quad Q_j=u_jP_j,\quad R_j=S_j/2^F.
$$

Prove selector and update agreement with the existing `SRT.div4` on the dyadic input domain at every $j\le N$. Transfer the representation and bound from `divRun_represents`, `div4_run_bound`, and `div4_error`:

$$
x=dQ_j+u_jR_j,qquad |R_j|\le(2/3)d,qquad |x/d-Q_j|\le(2/3)u_j.
$$

Show a trace for $x=3/4$, $d=1$. The first two digits are $1$ and $-1$. The observed approximations are $0,1,3/4$, and the decoded remainders are $3/16,-1/4,0$. This example exercises the signed selector and illustrates how the bound improves even when the approximation crosses the exact value. Use the fixed-width trace theorem as the template for Chapters 18–21. [Chapter 10 divider](../FormalArithmetic/SRT/Division.lean) · [Recurrence and invariants](../FormalArithmetic/SRT/Recurrence.lean)

## Remaining chapter targets

The architecture chapters supply independent specifications for result bits, exception order, flags, and destination writes. Use the established Chapter 5 format decoders and Chapter 6 rounding functions where the architectural policy agrees. Keep exceptional encodings and flags explicit. Introduce an Arm reference slice early for the later Arm circuits. Give a checked subcircuit credit for its own contract and list any pending integration theorem beside it.

| Chapter | First checked slice | Follow-on target |
| --- | --- | --- |
| **12 · SSE floating-point instructions** | Decode MXCSR and specify one scalar operation through input classification, computation, and result/writeback. Include denormals-are-zero, NaN and exception priority, masks, and sticky flags. | Extend to the supported scalar modes and operations, then packed lanes. Prove that any unmasked exception suppresses the packed destination update at the appropriate exception stage. Include flush-to-zero and the chapter's tininess rule. |
| **13 · x87 instructions** | Model one finite arithmetic operation and its exception path with the precision-control setting distinguished from the extended storage format. Specify status updates, including C1 where relevant. | Cover unsupported encodings, pseudo-denormals, NaN payload choice, and masked versus unmasked pre- and post-computation behavior. Use the chapter's scope for stack access and pending-exception entry behavior. |
| **14 · Arm floating-point instructions** | Define the book's AArch32 result-and-status reference independently of the new datapaths. Start with binary arithmetic and add square root, fused multiply-add, and scaling reference operations as their circuits need them. | Cover half, single, and double precision where the source applies. Check flush and default-NaN controls, signed zero, operand and NaN priority, before-rounding tininess, and accumulation of status flags. Verify a sampled-control wrapper against the reference. |
| **15 · RAC modeling language** | Finish the typed syntax, word-level lowering, trace semantics, and serial adder above. Publish this reader section first. | Add the bounded SRT bridge and the notation used by those examples. Grow the language with proved operations as a chapter needs them. |
| **16 · Double-precision multiplication and scaling** | Verify the 53-by-53-bit significand product and the decoded value of the Booth rows after compression. Reuse Chapters 8–9. | Specify the unrounded product and metadata handed to Chapter 17. Verify FMUL and FSCALE rounding, encoding, and flag updates against Chapter 14, targeting Theorems 16.1–16.2. |
| **17 · Double-precision addition and FMA** | For finite inputs, validate alignment with sticky bits, addition or cancellation, leading-zero prediction, normalization, and rounding. Reuse Chapters 6 and 8. | Complete the FADD wrapper and compose the Chapter 16 unrounded product with the adder for a single final rounding. Theorems 17.1–17.2 give the result and status targets. |
| **18 · Multi-precision radix-8 SRT division** | Start with a normalized scalar finite single-precision core. Relate the two remainder words and the on-the-fly quotient and quotient-minus-one words to the recurrence. Prove one digit before composing the two-digit cycle. | Prove both quantized estimate paths, initialization, post-rounding, and the Arm result and flags under Theorem 18.1. Extend to the other two precisions. |
| **19 · 64-bit integer division** | Verify early exits and power-of-two detection, including signed cases. Reuse the radix-8 core, beginning with 32-bit operands and an explicit digit count. | Validate leading-zero normalization, the variable-length schedule, and final signed adjustment and truncation toward zero. Cover both operand widths and signedness choices, the zero-divisor result, and the packing and low-bit result of Theorem 19.1. |
| **20 · Multi-precision radix-4 SRT square root** | Start with positive finite half-precision inputs. Verify exponent-parity normalization and the first digit, then prove that the selected threshold row is valid through the iterative states. | Decode the redundant remainder and root registers, use Chapter 10 root bounds and Chapter 7 square comparisons for rounding, and target Theorem 20.1 including flags and special cases. Give a separate correspondence proof for any grouped digit cycle. |
| **21 · Multi-precision radix-2 SRT division** | Verify a scalar lane with digits $-1,0,1$. Decode the sum of the signed remainder words, prove the selector and the remainder interval, and show the on-the-fly quotient relation. | Group the digit steps where the modeled schedule needs them. Add scalar and packed result encoding and flag aggregation, and target Theorem 21.1 on its stated input domain. |
| **22 · Graphics FMA** | Verify the exact 24-by-24-bit product, the effect of rescaling, and the specialized prefix-adder and unknown-order leading-zero stages. | Compose them into a singly rounded scaled sum for the numerical single-precision encodings and modes of Theorem 22.1. Include the signed-zero, subnormal, and overflow result rules in that contract. |

## Checkpoint order and completion

1. **Model core and adder.** Land the syntax, evaluator, lowering, trace, and serial adder theorem. Check simultaneous assignments with a two-register swap and check a carry across every column in a small word. Add a minimal C-like example alongside its constructor form.
2. **Finite-width approximation.** Land the radix-4 pilot with trace agreement, width bounds, and a built-in signed-floor selector. Verify the initial state, a negative remainder, and the completion boundary. Introduce reusable word-to-mathematics decoding lemmas where the two pilots share them.
3. **Architecture and datapath slices.** Start Chapter 14's reference before the full Arm integrations. Develop the Chapter 12 and 13 policies independently. Verify Chapter 16's multiplier and Chapter 17's finite adder as separate checkpoints, then the unrounded FMA interface. The smaller Chapters 18–21 cores and Chapter 22's multiplication, scaling, and adder pieces can proceed once their model primitives and reference contracts exist.
4. **Composition where tractable.** Add full rounding and exception wrappers after their component proofs pass. For a model that grows too large, land a proved phase with a typed interface, an observed-state invariant, and a test trace. Record the exact missing connection, such as the two-digit schedule, a packed output wrapper, or the FMA handoff. Retain larger integrated machines and close RTL scheduling comparisons for a subsequent pass.

### Reader, proof preservation, and CI

- Keep the existing Lean definitions, theorem statements, imports, and regression cases as the baseline. Add new modules and named bridge theorems. If a shared definition must be refactored, recheck the original theorem statements and public API as well as the new proof. Check that each checkpoint keeps the prior declaration inventory and the stock CI axiom audit, including the 424 existing public declarations at the start of this plan. Use the pinned toolchain and its bundled libraries.
- Expand the chapter ledger to 12–22 at the first implementation checkpoint. Use pending entries until a checked slice exists, then an in-progress page with links to the checked declarations. Give each new module one chapter manifest, and use qualified Lean links to share results across chapters. Put a “Start with the circuit model” link to Chapter 15 alongside the existing chapter ordering, and link the earlier adder and SRT explanations to their clocked counterparts.
- Put the tutorial in Lean narrative comments. For each machine, show the register widths and meanings, the next-state equations or C-like notation, and a short table with the clock, logical iteration, selected path or digit, and observed result. Explain the invariant and the boundary case that gives it meaning. Link the key Lean definitions and theorems and cite the relevant book section, figure, or algorithm. Use small diagrams and traces to make the reader usable on its own, and mark the precise domain of each proved contract.
- Open each numbered implementation checkpoint against the latest `main`. Run `bash scripts/verify.sh`, the Python reader tests, and `python3 -I -S scripts/checkpoint_reader.py` with a final `--check`. Check that the chapter references resolve and the earlier pages remain readable offline. Commit the regenerated HTML with the corresponding Lean changes, and squash-merge after CI passes. Record practical Lean and proof findings as the work progresses. [Checkpoint workflow](../README.md#checkpoints) · [Lean notes](lean-notes.md)
