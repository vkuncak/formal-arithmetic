import FormalArithmetic.SRT.Selection

/-!
# The two minimally redundant division tables

A single bad comparison threshold can send the remainder outside its
permitted range. Checking the table means checking intervals of
divisors, since many different operands address the same entry.
After prescaling, radix 4 needs four thresholds on an eighth-unit
grid. Radix 8 uses a finer grid and a divisor-dependent row. Pairs
of adjacent bins share rows, with four corrected cells as in Figure
10.3. The finite proofs check the endpoints of each bin. The endpoint
lemma extends those checks to every interior divisor and admissible
estimate.

## One shared row or one row per divisor range

The prescaled radix-4 divider keeps the same four boundaries for all
iterations and all divisors in its certified range. At each cycle the
estimate is in eighths of the shifted residual. The four stored integers
in `div4Threshold` separate five outputs, from $-2$ to $2$. For example,
estimates $-13$ and $-12$ take opposite sides of the lowest boundary and
select $-2$ and $-1$ respectively. The divisor multiples for this digit
set use a zero, the divisor, or its double, with the selected sign.

The radix-8 divider reads six divisor bits once to identify a bin. It
compares the shifted residual on a sixty-fourth grid against eight
thresholds from the corresponding row. `div8Threshold` implements the
pair-of-bins sharing and the four exceptional entries in Figure 10.3
(Russinoff §10.3). The bin width $1/128$ describes the divisor, while
the estimate unit $1/64$ describes the shifted residual.

`div4_table_certificate` and `div8_table_certificate` check both
divisor endpoints for each applicable cell. The two allowed threshold
edges are linear in the divisor, so `divBoundary_on_bin` extends those
checks to every divisor in between. For the one-step circuit contracts
see `div4_correct` and `div8_correct` (Lemmas 10.7 and 10.8).
-/

namespace FormalArithmetic.SRT
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- **Source:** Figure 10.2.
**Definition:** Thresholds in ascending digit order in eighths.
**Rationale:** Store scaled integers so all four comparisons are exact.
**Formalization:** Index zero is the boundary above digit minus two. -/
def div4Threshold (i : Nat) : Int := #[-12, -3, 4, 13][i]?.getD 0

/-- **Source:** Lemma 10.7.
**Definition:** The comparator input is an integer in eighths.
**Rationale:** The largest accepted threshold determines the signed quotient digit.
**Formalization:** Translate the selected natural index by minus two. -/
def div4Digit (A : Int) : Int := -2 + (selectIndex div4Threshold A 4 : Nat)

/-- **Source:** Lemma 10.7.
**Statement:** Certify both endpoints of the prescaled divisor interval for all four comparisons.
**Proof:** Reduce the eight rational endpoints in the kernel.
**Formalization:** Quantify over a bounded comparison index. -/
theorem div4_table_certificate : ∀ i : Fin 4,
    DivBoundary 8 (63/64) (2/3) (-2 + (i.val : Rat) + 1) (div4Threshold i) ∧
    DivBoundary 8 (9/8) (2/3) (-2 + (i.val : Rat) + 1) (div4Threshold i) := by decide +kernel

/-- **Source:** Lemma 10.7.
**Statement:** The actual radix-4 comparator maintains the residual bound whenever the
input estimate is within one grid unit of the shifted remainder.
**Proof:** Extend each certified endpoint comparison over the divisor interval, then apply the digit selection lemma.
**Formalization:** The circuit may supply any integer estimate with error at most one scaled unit. -/
theorem div4_correct (d : Rat) (s : State) (A : Int)
    (dl : 63/64 ≤ d) (dh : d ≤ 9/8)
    (rl : -(2/3 * d) ≤ s.remainder) (rh : s.remainder ≤ 2/3 * d)
    (lo : (A : Rat) - 1 ≤ 8 * (4 * s.remainder))
    (hi : 8 * (4 * s.remainder) ≤ (A : Rat) + 1) :
    let t := divStep 4 d s (div4Digit A);
    -(2/3 * d) ≤ t.remainder ∧ t.remainder ≤ 2/3 * d := by
  apply divStep_bound
  apply div_select_admissible div4Threshold A 4 d (2/3) 8 s (-2) 4 (by decide)
  · grind
  · grind
  · exact lo
  · exact hi
  · intro i h
    have cert := div4_table_certificate ⟨i, h⟩
    exact divBoundary_on_bin dl dh cert.1 cert.2

/-- **Source:** Figure 10.1.
**Definition:** Prescaling multiplier for each three-bit divisor bin.
**Rationale:** Each of the eight multipliers narrows the divisor range.
**Formalization:** Represent the multipliers as exact multiples of one sixteenth. -/
def prescale4 (i : Fin 8) : Rat :=
  ((#v[16, 14, 13, 12, 11, 10, 9, 9] : Vector Nat 8)[i] : Rat) / 16

/-- **Source:** Eq. (10.9).
**Statement:** Prescaling gives the required common divisor range for all eight bins.
**Proof:** Check both endpoints of each bin and use linearity between them.
**Formalization:** The index is supplied with the interval it describes. -/
theorem prescale4_range (i : Fin 8) (d : Rat)
    (hl : 1 + (i.val : Rat) / 8 ≤ d) (hr : d ≤ 1 + ((i.val : Rat) + 1) / 8) :
    63/64 ≤ prescale4 i * d ∧ prescale4 i * d ≤ 9/8 := by
  have cert : ∀ i : Fin 8,
      63/64 ≤ prescale4 i * (1 + (i.val : Rat) / 8) ∧
      prescale4 i * (1 + (i.val : Rat) / 8) ≤ 9/8 ∧
      63/64 ≤ prescale4 i * (1 + ((i.val : Rat) + 1) / 8) ∧
      prescale4 i * (1 + ((i.val : Rat) + 1) / 8) ≤ 9/8 := by decide +kernel
  obtain ⟨a, b, c, e⟩ := cert i
  exact linear_on_bin _ _ _ _ _ _ hl hr a c b e

/-- **Source:** Figure 10.3. Numerators in sixty-fourths, ordered from digit $4$ to $-3$. -/
private def div8Rows : Array (Array Int) :=
  #[#[115, 82, 50, 16, -16, -48, -81, -112],
    #[118, 84, 50, 16, -16, -50, -83, -116],
    #[121, 86, 52, 16, -16, -52, -86, -120],
    #[125, 90, 54, 18, -18, -54, -88, -124],
    #[128, 92, 54, 18, -18, -54, -90, -127],
    #[132, 94, 56, 18, -18, -56, -94, -131],
    #[135, 96, 58, 18, -18, -58, -96, -134],
    #[139, 100, 60, 20, -20, -60, -98, -138],
    #[142, 102, 60, 20, -20, -60, -100, -141],
    #[146, 104, 62, 20, -20, -62, -104, -144],
    #[150, 106, 64, 20, -20, -64, -106, -148],
    #[152, 108, 64, 20, -20, -64, -108, -152],
    #[156, 112, 66, 22, -22, -66, -112, -156],
    #[160, 114, 68, 22, -22, -68, -114, -158],
    #[164, 116, 70, 24, -24, -70, -116, -162],
    #[166, 118, 70, 24, -24, -70, -118, -166],
    #[170, 120, 72, 24, -24, -72, -120, -170],
    #[173, 124, 73, 24, -24, -72, -124, -172],
    #[176, 126, 76, 24, -24, -76, -124, -176],
    #[180, 128, 76, 24, -24, -76, -128, -180],
    #[184, 132, 78, 24, -24, -78, -132, -184],
    #[188, 134, 80, 28, -28, -80, -134, -188],
    #[190, 136, 82, 28, -28, -82, -136, -190],
    #[194, 138, 82, 28, -28, -82, -138, -194],
    #[198, 140, 84, 28, -28, -84, -140, -198],
    #[200, 142, 84, 28, -28, -84, -142, -200],
    #[204, 146, 86, 28, -28, -86, -146, -204],
    #[208, 148, 88, 28, -28, -88, -148, -208],
    #[212, 152, 90, 28, -28, -90, -152, -212],
    #[214, 152, 90, 28, -28, -90, -152, -214],
    #[218, 154, 94, 28, -28, -94, -154, -218],
    #[222, 158, 94, 32, -32, -94, -158, -222]]

/-- **Source:** Figure 10.3, including its four low-bin corrections.
**Definition:** Boundary zero raises the default digit from $-4$ to $-3$.
**Rationale:** Adjacent pairs of bins share a row except for the four entries singled out by the figure.
**Formalization:** Reverse the column order when addressing the descending printed rows. -/
def div8Threshold (bin : Fin 64) (i : Nat) : Int :=
  match bin.val, i with
  | 0, 7 => 113
  | 1, 0 => -114
  | 2, 7 => 117
  | 3, 0 => -117
  | b, n => ((div8Rows[b / 2]?.getD #[])[7 - n]?).getD 0

/-- **Source:** Lemma 10.8.
**Definition:** Greatest accepted radix-8 digit.
**Rationale:** Descending comparison selects the largest successful digit.
**Formalization:** Use the finite six-bit divisor bin to choose the threshold table. -/
def div8Digit (bin : Fin 64) (A : Int) : Int := -4 + (selectIndex (div8Threshold bin) A 8 : Nat)

/-- **Source:** Eq.
**Definition:** (10.12). Lower endpoint of the normalized divisor bin.
**Rationale:** A bin spans one step of the divisor grid starting at one half.
**Formalization:** Index bins from zero through sixty-three. -/
def div8Left (bin : Fin 64) : Rat := 1/2 + (bin.val : Rat) / 128

/-- **Source:** Eq. (10.14), Figure 10.3.
**Statement:** The 512 threshold cells satisfy the required inequalities at both endpoints.
**Proof:** Exhaust both finite index types by kernel reduction.
**Formalization:** Check the compact table after applying all four exceptional cells. -/
theorem div8_table_certificate : ∀ b : Fin 64, ∀ i : Fin 8,
    DivBoundary 64 (div8Left b) (4/7) (-4 + (i.val : Rat) + 1) (div8Threshold b i) ∧
    DivBoundary 64 (div8Left b + 1/128) (4/7) (-4 + (i.val : Rat) + 1) (div8Threshold b i) := by
  decide +kernel

/-- **Source:** Lemma 10.8.
**Statement:** For any divisor in the selected bin and any accurate grid estimate,
the printed radix-8 table preserves the scaled residual bound.
**Proof:** Interpolate the endpoint inequalities within the bin and use the selector theorem.
**Formalization:** Bounds hold for every remainder estimate within a unit on the scaled grid. -/
theorem div8_correct (b : Fin 64) (d : Rat) (s : State) (A : Int)
    (dl : div8Left b ≤ d) (dh : d ≤ div8Left b + 1/128)
    (rl : -(4/7 * d) ≤ s.remainder) (rh : s.remainder ≤ 4/7 * d)
    (lo : (A : Rat) - 1 ≤ 64 * (8 * s.remainder))
    (hi : 64 * (8 * s.remainder) ≤ (A : Rat) + 1) :
    let t := divStep 8 d s (div8Digit b A);
    -(4/7 * d) ≤ t.remainder ∧ t.remainder ≤ 4/7 * d := by
  apply divStep_bound
  apply div_select_admissible (div8Threshold b) A 8 d (4/7) 64 s (-4) 8 (by decide)
  · grind
  · grind
  · exact lo
  · exact hi
  · intro i h
    have cert := div8_table_certificate b ⟨i, h⟩
    exact divBoundary_on_bin dl dh cert.1 cert.2

end FormalArithmetic.SRT
