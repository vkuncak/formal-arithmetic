# Datapath and circuit plan for Chapters 12–22

Start with the modeling language from Chapter 15. The first design is a parallel-prefix adder whose wiring can be checked against Chapter 8. The second is a finite-word SRT digit datapath whose intermediate approximations can be checked against Chapter 10. Together they exercise combinational evaluation, arithmetic invariants, and the interpretation of clocked state in the RAC-inspired Lean language. Use the existing Chapters 1–11 as the arithmetic reference throughout. [Monograph](https://doi.org/10.1007/978-3-030-87181-9) · [Chapters 1–11 plan](formalization-plan.md) · [Coverage ledger](../book/progress.json)

## Choosing the circuit boundary

Sketch the data dependencies first. Temporaries name wires, independent operations can run concurrently, and a fixed loop over columns or lanes can generate repeated wiring. A Lean recursion, a RAC assignment, or an induction index supplies a clock boundary only when the design gives it that meaning. Where the text leaves timing open, present the combinational function or digit transformation and its theorem. If a particular register placement helps explain the interface, label it as a modeling choice and retain the theorem about the underlying datapath.

Use three distinct quantities in explanations. **Combinational depth** counts operations on a longest dependency path under a stated cost model, for example prefix joins between input carry pairs and one output carry. **Latency** counts clock intervals from input acceptance to the corresponding valid output. **Initiation interval** counts cycles between successive accepted inputs under stated interface conditions. Grouping two digits can reduce the number of register crossings while lengthening the combinational path. Adding a pipeline cut can shorten the path per stage while increasing latency. Wiring, fanout, and cell delays matter to physical timing. Quote a delay or frequency only with its implementation and measurement context.

Two open designs illustrate these choices.

- In FPnew the designer configures pipeline registers by operation group and format. The FMA arithmetic contract can serve multiple register placements. Use that distinction when writing the Chapter 17 arithmetic theorem and its scheduled wrapper. [Mach et al., *FPnew*, p. 5](https://arxiv.org/pdf/2007.01530#page=5)
- Rocket’s integer divider chains a configurable number of conditional subtraction steps before writing its remainder, and has an optional early-out path. Its RTL illustrates the distinction between a digit transformation and a register update. For the SRT selectors and schedules below, use Russinoff’s chapters as the source. [Rocket MulDiv RTL, division logic](https://github.com/chipsalliance/rocket-chip/blob/2783ffb37ed8fc9530922c21c74ede79b31bfec0/src/main/scala/rocket/Multiplier.scala#L129-L161)

## Chapter 15 first

### The language and the circuit

- **Typed syntax trees.** Start with Lean inductive types for flags, fixed-width words, typed references, and expressions. Use a finite layout for inputs, registers, and local bindings. Include literals, reads, local bindings, bitwise operations, add and subtract, shifts, slices, concatenation, signed and unsigned comparisons, and a conditional. Give widening, narrowing, and sign extension explicit constructors. Add word multiplication and finite constant tables when a pilot needs them. Keep each table address either bounded by construction or paired with defined out-of-range behavior and a proof that legal runs stay in range.
- **Wires and registers.** A local binding shares a combinational value. A conditional selects between its inputs, and a statically bounded expansion can generate a prefix network or packed lanes. At an explicit clock boundary, expressions read the old registers and all enabled updates commit together. A register with a disabled update holds its value. Introduce a finite control phase or counter when the modeled design uses feedback or must track a transaction.
- **Word-level lowering.** Map the syntax trees to a finite graph of named word operations, input ports, register outputs, and next-state drivers. Keep the combinational graph acyclic and use registers for feedback. Share the wire produced by a local binding. Give the graph its own evaluator and prove that it agrees with the syntax evaluator on expressions, next registers, and next control phase. This gives a structurally inspectable circuit and a semantics-preserving mapping that can be tested independently. Chapter 8's [gate expressions](../FormalArithmetic/Add/Circuit.lean) and [shared netlists](../FormalArithmetic/Add/CircuitNetlist.lean) are a precedent for this proof structure.
- **C-like notation.** Use named temporaries, familiar operators, braces, and explicit next-register assignments where a small scoped Lean syntax can express them cleanly. Start with constructors and add notation that elaborates to those same trees. Compare the elaborated trees in tests. A prefix join can bind a wire as `let g = hi.g | (hi.p & lo.g);`. For registers, a possible swap example is `tick { next x = y; next y = x; }`. The two right-hand sides see the old registers, so the example distinguishes clocked writes from local bindings. Width and signedness stay visible in the typed expressions. RAC §15.4 uses exact register arithmetic before assignment truncation. Represent that behavior where needed by widening intermediate wires and making the truncation explicit. A standalone RAC-compatible parser, broad C++ syntax, and RTL export can wait for a separate pass. [Chapter 15](https://doi.org/10.1007/978-3-030-87181-9_15)

### Results and proof obligations

For a combinational block, prove that evaluating the lowered acyclic graph on legal inputs yields the source expression's value and refines the independent arithmetic specification. Prove an internal invariant on the wires where it is informative, such as the interval covered by a prefix pair or the weighted sum of a compressor layer. Give widths, signedness, and bounds for intermediate values, or prove the required equality modulo the word width before decoding.

For a machine with registers, let `stateAt 0` be the initialized state. Tick `t` samples its inputs and commits `stateAt (t + 1)`. Define `resultAt t := observe (stateAt t)` for every state, including initialization. Prove that lowering preserves initialization, transitions, and observations. Relate decoded registers at each reachable edge to the arithmetic invariant. A free-running pipeline can have several transactions in flight. Relate each valid output to its own accepted operands and state the enable or stall assumptions. For a terminating feedback machine, prove progress after acceptance and the interface’s specified behavior on completion.

These are proposed theorem shapes. Here `j` counts logical digits. For an iterative design, `digitsAt t` counts completed digits at the observed edge of the current transaction.

```text
eval_lower P x
  evalGraph (lower P) x = evalExpr P x

lower_resultAt P stream t
  resultAt (lower P) stream t = sourceResultAt P stream t

digit_refinement x j
  decode (digitRun x j) = referenceRun x j

edge_invariant M stream t
  LegalTrace M stream t → Active M stream t →
    Inv (acceptedInputsAt M stream t) (digitsAt M stream t) (resultAt M stream t)

finish M stream acceptedAt
  LegalOperation M stream acceptedAt →
    ∃ k ≤ latencyBound M,
      firstDone M stream acceptedAt (acceptedAt + k) ∧
      outputAt M stream (acceptedAt + k) = spec (acceptedInputs M stream acceptedAt)
```

Define the acceptance edge from the chosen interface and measure latency from that edge. State any flag, destination-write, or output-valid guarantees alongside the result bits. When a clock groups several logical digits, prove that its next-state function refines their composition. Intermediate digit values remain available for the proof even when only the final value in the group crosses a register.

## Two bridges to the existing proofs

### Parallel-prefix adder

Use the Kogge–Stone network of §8.2 (Definition 8.6 and Fig. 8.10). At width $w=2^d$, each column starts with a pair $(G,P)$ describing its carry output $G\lor(P\land c)$ for either incoming carry $c$. Joining neighboring blocks composes their carry functions. At level $s$, the pair ending at column $i$ summarizes columns $\max(0,i+1-2^s)$ through $i$. The next level can compute all its joins concurrently from wires at the preceding level. After $d$ join levels each column has its entire low prefix. Apply the original carry-in to these pairs to recover the carries, the sum bits, and the final carry-out.

The first checkpoint should lower this wiring from the DSL, prove the interval invariant by level, and derive the widened sum equation from `koggeStone_eq` and `addKoggeStone_correct`. Compare the lowered result with the existing gate model via `koggeStone_eval`. Illustrate $1111_2+0001_2$ with zero carry-in. Column 0 generates a carry and columns 1 through 3 propagate it. After the two join levels the output is $0000_2$ with carry 1. Check the lowered graph against the four-bit SVG. It has three independent joins in the first level and two in the second. The sum equation alone would also hold for a ripple network, so use these connections to check the intended topology. Chapter 22 §22.4 gives a second use of prefix structure, a Han–Carlson adder chosen to make the sign available early. [Chapter 8 arithmetic proofs](../FormalArithmetic/Add/ParallelPrefix.lean) · [Gate model](../FormalArithmetic/Add/Circuit.lean) · [Four-bit diagram](../book/figures/kogge-stone-4.svg)

### Finite-width radix-4 SRT digit datapath

Begin with already prescaled positive dyadic inputs $0<x<2d$ and $63/64\le d\le9/8$. A first small instance can fix $d=1$. Store $D=2^F d$, signed $S_j=2^F R_j$, and signed digit accumulator $P_j$. Choose $F\ge5$ with enough fractional bits to represent $d$ and $x/4$ exactly. Store $P_0=0$ and $R_0=x/4$. The combinational digit function computes the signed estimate $\lfloor32S_j/2^F\rfloor$, selects $k_j$ from the four verified thresholds, and returns $S_{j+1}=4S_j-k_jD$ and $P_{j+1}=4P_j+k_j$. Both use the same selected digit. Select the small multiples with shifts and a multiplexer. An arithmetic right shift by $F-5$ computes this estimate and therefore floors even when the remainder is negative.

For a configured maximum of $N$ digits, size the accumulator and remainder from explicit bounds. For instance $|P_j|\le 2(4^j-1)/3$ follows from $|k_j|\le2$. Widen the remainder update before proving that its result fits the stored register. In the proof, decode

$$
u_j=4(1/4)^j,\quad Q_j=u_jP_j,\quad R_j=S_j/2^F.
$$

Prove selector and update agreement with the existing `SRT.div4` on the dyadic input domain at every $j\le N$. The existing theorems `divRun_represents`, `div4_run_bound`, and `div4_error` then give

$$
x=dQ_j+u_jR_j,qquad |R_j|\le(2/3)d,qquad |x/d-Q_j|\le(2/3)u_j.
$$

Show a table indexed by digit $j$ for $x=3/4$, $d=1$. The first two digits are $1$ and $-1$. The observed approximations are $0,1,3/4$, and the decoded remainders are $3/16,-1/4,0$. The negative remainder shows the approximation crossing the exact value while its error bound shrinks.

For the first clocked arithmetic example, use Chapter 18’s radix-8 divider and its own selector. Port the proof pattern to its two distinct estimate paths. Section 18.1 puts the first digit before the iterative loop. After $c$ completed iterative clocks, the registered quotient and remainder must decode to the reference values after $1+2c$ digits. Prove this first for the finite normalized core. It gives the reader a clock-edge approximation bound with a schedule traceable to the text. [Chapter 10 divider](../FormalArithmetic/SRT/Division.lean) · [Recurrence and invariants](../FormalArithmetic/SRT/Recurrence.lean)

## Remaining chapter targets

The architecture chapters supply independent specifications for result bits, exception order, flags, and destination writes. Use the established Chapter 5 format decoders and Chapter 6 rounding functions where the architectural policy agrees. Keep exceptional encodings and flags explicit. Introduce an Arm reference slice early for the later Arm circuits. Specify architectural exception priority and writeback in Chapters 12–14 independently of any execution latency. Give a checked subcircuit credit for its own contract and list any pending integration theorem beside it.

| Chapter | First checked slice | Follow-on target |
| --- | --- | --- |
| **12 · SSE floating-point instructions** | Decode MXCSR and specify one scalar operation through input classification, computation, and result/writeback. Include denormals-are-zero, NaN and exception priority, masks, and sticky flags. | Extend to the supported scalar modes and operations, then packed lanes. Prove that any unmasked exception suppresses the packed destination update at the appropriate exception stage. Include flush-to-zero and the chapter's tininess rule. |
| **13 · x87 instructions** | Model one finite arithmetic operation and its exception path with the precision-control setting distinguished from the extended storage format. Specify status updates, including C1 where relevant. | Cover unsupported encodings, pseudo-denormals, NaN payload choice, and masked versus unmasked pre- and post-computation behavior. Use the chapter's scope for stack access and pending-exception entry behavior. |
| **14 · Arm floating-point instructions** | Define the book's AArch32 result-and-status reference independently of the new datapaths. Start with binary arithmetic and add square root, fused multiply-add, and scaling reference operations as their circuits need them. | Cover half, single, and double precision where the source applies. Check flush and default-NaN controls, signed zero, operand and NaN priority, before-rounding tininess, and accumulation of status flags. Verify a sampled-control wrapper against the reference. |
| **15 · RAC modeling language** | Finish the typed syntax, word-level lowering, trace semantics, and combinational prefix adder above. Publish this reader section first. | Add the bounded SRT bridge and the notation used by those examples. Grow the language with proved operations as a chapter needs them. |
| **16 · Double-precision multiplication and scaling** | Verify the 53-by-53-bit significand product and the decoded value of the Booth rows after compression. Show the compressor tree of §16.2 as layers of independent 3:2 reductions. Reuse Chapters 8–9. | Specify the unrounded product and metadata handed to Chapter 17. Verify FMUL and FSCALE rounding, encoding, and flag updates against Chapter 14, targeting Theorems 16.1–16.2. |
| **17 · Double-precision addition and FMA** | For finite inputs, validate alignment with sticky bits, addition or cancellation, leading-zero prediction, normalization, and rounding. The chapter introduction (p. 297) describes two cycles for `fadd64`. In the first, leading-zero anticipation overlaps the aligning shift and addition. In the second, the design computes the exponent, rounds, and detects post-computation exceptions. Reuse Chapters 6 and 8. | Complete the FADD wrapper and compose the Chapter 16 unrounded product with the adder for a single final rounding. Theorems 17.1–17.2 give the result and status targets. |
| **18 · Multi-precision radix-8 SRT division** | Start with a normalized scalar finite single-precision core. Relate the two remainder words and the on-the-fly quotient and quotient-minus-one words to the recurrence. Prove the first digit and a single iterative digit on its stated selector domain. | Compose the two distinct estimate paths into the iterative clock of §18.1 and prove its edge invariant. Connect initialization and post-rounding to the Arm result and flags under Theorem 18.1. Extend to the other two precisions. |
| **19 · 64-bit integer division** | Verify early exits and power-of-two detection, including signed cases. Reuse the radix-8 core, beginning with 32-bit operands and an explicit digit count. | Validate leading-zero normalization, the variable-length schedule of §19.3 (the penultimate clock skips its second digit when the digit count $N>2$ is even), and final signed adjustment and truncation toward zero. Cover both operand widths and signedness choices, the zero-divisor result, and the packing and low-bit result of Theorem 19.1. |
| **20 · Multi-precision radix-4 SRT square root** | Start with positive finite half-precision inputs. Verify exponent-parity normalization and the first digit, then prove that the selected threshold row is valid through the iterative states. | Decode the redundant remainder and root registers, use Chapter 10 root bounds and Chapter 7 square comparisons for rounding, and target Theorem 20.1 including flags and special cases. Relate two RAC loop iterations to one iterative RTL clock as described in §20.2. |
| **21 · Multi-precision radix-2 SRT division** | Verify a scalar lane with digits $-1,0,1$. Decode the sum of the signed remainder words, prove the selector and the remainder interval, and show the on-the-fly quotient relation. | After the initial digit, relate each iterative clock to three digit steps (§21.1). Compose the independent packed lanes in parallel, prove result encoding and flag aggregation, and target Theorem 21.1 on its stated input domain. |
| **22 · Graphics FMA** | Verify the exact 24-by-24-bit product, the effect of rescaling, and the specialized prefix-adder and unknown-order leading-zero stages. | Compose them into a singly rounded scaled sum for the numerical single-precision encodings and modes of Theorem 22.1. Include the signed-zero, subnormal, and overflow result rules in that contract. |

## Checkpoint order and completion

1. **Model core and adder.** Land the typed syntax, evaluators, lowering, and prefix adder theorem. Use the four-bit network to check connectivity and the arbitrary-depth theorem to cover power-of-two widths. Exercise the trace semantics and simultaneous commit with the two-register swap. Add a minimal C-like example alongside its constructor form.
2. **Finite-width approximation.** Land the combinational radix-4 digit and its scaled-word invariant. Check initialization, a negative remainder, and the final configured digit. Use Chapter 18’s normalized core for the first arithmetic feedback model once its radix-8 estimates are proved. Introduce reusable word-to-mathematics decoding lemmas where the two pilots share them.
3. **Architecture and datapath slices.** Start Chapter 14's reference before the full Arm integrations. Develop the Chapter 12 and 13 policies independently. Verify Chapter 16's multiplier and Chapter 17's finite adder as separate checkpoints, then the unrounded FMA interface. The smaller Chapters 18–21 cores and Chapter 22's multiplication, scaling, and adder pieces can proceed once their model primitives and reference contracts exist.
4. **Composition where tractable.** Add full rounding and exception wrappers after their component proofs pass. For a model that grows too large, land a proved subcircuit with a typed interface, a contract for its outputs, and a worked example. Record the exact missing connection, such as the two-digit schedule, a packed output wrapper, or the FMA handoff. Retain larger integrated machines and close RTL scheduling comparisons for a subsequent pass.

### Reader, proof preservation, and CI

- Keep the existing Lean definitions, theorem statements, imports, and regression cases as the baseline. Add new modules and named bridge theorems. If a shared definition must be refactored, recheck the original theorem statements and public API as well as the new proof. Check that each checkpoint keeps the prior declaration inventory and the stock CI axiom audit, including the 424 existing public declarations at the start of this plan. Use the pinned toolchain and its bundled libraries.
- Expand the chapter ledger to 12–22 at the first implementation checkpoint. Use pending entries until a checked slice exists, then an in-progress page with links to the checked declarations. Give each new module one chapter manifest, and use qualified Lean links to share results across chapters. Put a “Start with the circuit model” link to Chapter 15 alongside the existing chapter ordering, and link the earlier adder and SRT explanations to the new datapath models.
- Put the tutorial in Lean narrative comments. Explain the word widths and the C-like expressions. For a combinational example, draw dependencies in a small SVG and walk one input through named wires or layers. For an iterative example, show the digit index, chosen digit, and decoded approximation. Where the model has registers, mark the actual clock boundaries and distinguish internal wire values from registered observations. Explain the invariant and the boundary case that gives it meaning. Link the key Lean definitions and theorems and cite the relevant book section, figure, or algorithm. Use small diagrams and traces to make the reader usable on its own, and mark the precise domain of each proved contract.
- Open each numbered implementation checkpoint against the latest `main`. Run `bash scripts/verify.sh`, the Python reader tests, and `python3 -I -S scripts/checkpoint_reader.py` with a final `--check`. Check that the chapter references resolve and the earlier pages remain readable offline. Commit the regenerated HTML with the corresponding Lean changes, and squash-merge after CI passes. Record practical Lean and proof findings as the work progresses. [Checkpoint workflow](../README.md#checkpoints) · [Lean notes](lean-notes.md)
