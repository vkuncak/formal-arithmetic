import FormalArithmetic.SRT.DivisionTables

/-!
# Running the SRT dividers

To try a digit table on concrete operands, one needs a source for its
remainder estimate. The executable drivers floor the exact scaled
remainder to obtain an integer. A circuit can obtain a suitable
estimate from leading bits instead. The selector proofs specify how
accurate that estimate must be. In radix 8 the divisor stays fixed
through the run, so every iteration addresses the same six-bit
divisor bin.

For example, after six radix-8 digits with dividend $7/8$ and divisor $3/4$,
the output place is $8^{-5}$ and the exact quotient $7/6$ lies within four
sevenths of that place of the partial quotient.

## Follow the first radix-8 digit

For that dividend and divisor, the bin is
$\lfloor 128(3/4-1/2)\rfloor=32$. The initial state has $Q_0=0$,
$u_0=8$, and $R_0=7/64$. The first scaled estimate is
$64\cdot 8R_0=56$. Row 32 selects digit one, so $Q_1=1$ and
$R_1=7/8-3/4=1/8$. These values still decode to $7/8$ because the new
place is one. The next cycle reuses the same row with a new estimate.

To run this datapath, see `div8` and `div8Bin` (§10.3, Eq. (10.12)).
To run the single-row radix-4 loop after scaling the operands, see
`div4` (§10.2, Lemma 10.7). The exact decoding equation translates
a residual bound into a quotient bound, since $x/d-Q=uR/d$.
`div8_error` and `div4_error` give the resulting brackets after
any requested number of cycles (Eq. (10.7)).
-/

namespace FormalArithmetic.SRT

private theorem floor_estimate (w : Rat) :
    (w.floor : Rat) - 1 ≤ w ∧ w ≤ (w.floor : Rat) + 1 := by
  have h := Rat.floor_le w
  have upper := Rat.lt_floor_add_one w
  simp only [Rat.intCast_add, Rat.intCast_one] at upper
  grind

/-- **Source:** §§10.1–10.2.
**Definition:** Run the radix-4 comparator using eight estimate units per shifted remainder.
**Rationale:** Flooring the scaled shifted remainder satisfies the grid accuracy hypothesis.
**Formalization:** This driver takes both inputs after prescaling. -/
def div4 (x d : Rat) : Nat → State :=
  run (divStep 4 d) (fun _ s => div4Digit (8 * (4 * s.remainder)).floor) (divInit x 4)

/-- **Source:** Eq. (10.12).
**Definition:** Select the divisor bin by the first six bits after the leading half.
**Rationale:** The normalized divisor lies between one half and one.
**Formalization:** The remainder modulo 64 gives a total function; the range proof removes it. -/
def div8Bin (d : Rat) : Fin 64 :=
  Fin.ofNat 64 (128 * (d - 1/2)).floor.toNat

/-- **Source:** Eq. (10.12).
**Statement:** The actual divisor lies in its computed bin on the normalized domain.
**Proof:** Bound the floor between zero and sixty-three, then remove the modulus.
**Formalization:** A half-open input domain selects the final bin unambiguously. -/
theorem div8Bin_range (d : Rat) (lo : 1/2 ≤ d) (hi : d < 1) :
    div8Left (div8Bin d) ≤ d ∧ d ≤ div8Left (div8Bin d) + 1/128 := by
  let z := (128 * (d - 1/2)).floor
  have hz : 0 ≤ z := Rat.le_floor_iff.mpr (by grind)
  have ht : z < 64 := Rat.floor_lt_iff.mpr (by grind)
  have hcast : (z.toNat : Int) = z := Int.toNat_of_nonneg hz
  have hb : z.toNat < 64 := by omega
  have hh : (div8Bin d).val = z.toNat := Nat.mod_eq_of_lt hb
  have hrat := congrArg (fun i : Int => (i : Rat)) hcast
  simp only [Rat.intCast_natCast] at hrat
  have l := Rat.floor_le (128 * (d - 1/2))
  have h := Rat.lt_floor_add_one (128 * (d - 1/2))
  change (z : Rat) ≤ _ at l
  change _ < ((z + 1 : Int) : Rat) at h
  simp only [Rat.intCast_add, Rat.intCast_one] at h
  dsimp [div8Left]
  rw [hh, hrat]
  grind

/-- **Source:** §§10.1 and 10.3.
**Definition:** Run the radix-8 divider on normalized input, using the compact divisor table.
**Rationale:** The divisor bin is fixed throughout the recurrence.
**Formalization:** Obtain the integer estimate by flooring the exact shifted remainder in grid units. -/
def div8 (x d : Rat) : Nat → State :=
  let bin := div8Bin d
  run (divStep 8 d) (fun _ s => div8Digit bin (64 * (8 * s.remainder)).floor) (divInit x 8)

/-- **Source:** Eq. (10.3).
**Statement:** Each division digit contracts the place by one factor of the radix.
**Proof:** Induct on the iteration and expand the next place.
**Formalization:** The nonnegative step count is the exponent of the inverse radix. -/
theorem divRun_place (x r d : Rat) (sel : Nat → State → Int) (j : Nat) :
    (run (divStep r d) sel (divInit x r) j).place = r * (r⁻¹) ^ j := by
  induction j with
  | zero => simp [run, divInit]
  | succ j ih => simp only [run, divStep, ih, Rat.div_def, Rat.pow_succ]; grind

/-- **Source:** Lemmas 10.2 and 10.7.
**Statement:** Every iteration of the prescaled radix-4 division has a bounded residual.
**Proof:** Apply the verified comparator to the floor estimate at each iteration.
**Formalization:** Allow every positive dividend below twice the prescaled divisor. -/
theorem div4_run_bound (x d : Rat) (dl : 63/64 ≤ d) (dh : d ≤ 9/8)
    (xl : 0 < x) (xh : x < 2*d) (j : Nat) :
    -(2/3 * d) ≤ (div4 x d j).remainder ∧ (div4 x d j).remainder ≤ 2/3 * d := by
  induction j with
  | zero => dsimp [div4, run, divInit]; grind
  | succ j ih =>
    let s := div4 x d j
    have h := floor_estimate (8 * (4 * s.remainder))
    exact div4_correct d s _ dl dh ih.1 ih.2 h.1 h.2

/-- **Source:** Lemmas 10.2 and 10.8.
**Statement:** Every iteration of the normalized radix-8 division has a bounded residual.
**Proof:** The divisor stays in the chosen bin and the floored estimate meets its error margin.
**Formalization:** No bound on the iteration count is required. -/
theorem div8_run_bound (x d : Rat) (dl : 1/2 ≤ d) (dh : d < 1)
    (xl : 0 < x) (xh : x < 2*d) (j : Nat) :
    -(4/7 * d) ≤ (div8 x d j).remainder ∧ (div8 x d j).remainder ≤ 4/7 * d := by
  induction j with
  | zero => dsimp [div8, run, divInit]; grind
  | succ j ih =>
    let s := div8 x d j
    have h := floor_estimate (64 * (8 * s.remainder))
    have bin := div8Bin_range d dl dh
    exact div8_correct (div8Bin d) d s _ bin.1 bin.2 ih.1 ih.2 h.1 h.2

/-- **Source:** Eq. (10.7).
**Statement:** The signed quotient error is bounded by the place times the redundancy factor.
**Proof:** Scale the signed residual bound by the nonnegative place and cancel the positive divisor.
**Formalization:** Both endpoints compare the exact rational quotient with the partial quotient. -/
theorem quotient_error (x d ρ : Rat) (s : State) (hd : 0 < d) (hu : 0 ≤ s.place)
    (hx : d * s.value + s.place * s.remainder = x)
    (bound : -(ρ*d) ≤ s.remainder ∧ s.remainder ≤ ρ*d) :
    s.value - ρ*s.place ≤ x/d ∧ x/d ≤ s.value + ρ*s.place := by
  have l := Rat.mul_le_mul_of_nonneg_left bound.1 hu
  have h := Rat.mul_le_mul_of_nonneg_left bound.2 hu
  have eq := Rat.div_mul_cancel (a := x) (b := d) (by grind)
  have cancel {a b : Rat} (h : a*d ≤ b*d) : a ≤ b := by
    apply Decidable.byContradiction
    intro hn
    have hh : b < a := by grind
    have := Rat.mul_lt_mul_of_pos_right hh hd
    grind
  exact ⟨cancel (by grind), cancel (by grind)⟩

/-- **Source:** Eqs. (10.6)–(10.7) and Lemma 10.7.
**Statement:** After any number of radix-4 digits, the emitted value brackets the exact quotient
with error at most two thirds of its current place.
**Proof:** Combine exact decoding, positive place, and the verified run invariant.
**Formalization:** The place is $4(1/4)^j$ even when no digit has yet been emitted. -/
theorem div4_error (x d : Rat) (dl : 63/64 ≤ d) (dh : d ≤ 9/8)
    (xl : 0 < x) (xh : x < 2*d) (j : Nat) :
    let q := (div4 x d j).value
    q - (2/3)*(4*(1/4)^j) ≤ x/d ∧ x/d ≤ q + (2/3)*(4*(1/4)^j) := by
  let s := div4 x d j
  have place : s.place = 4*(1/4)^j := by
    rw [show (1/4 : Rat) = (4 : Rat)⁻¹ by decide +kernel]
    exact divRun_place x 4 d _ j 
  have pos := Rat.pow_nonneg (n := j) (show (0 : Rat) ≤ 1/4 by decide +kernel)
  have err := quotient_error x d (2/3) s (by grind) (by rw [place]; grind)
    (divRun_represents x 4 d (by decide +kernel) _ j) (div4_run_bound x d dl dh xl xh j)
  rwa [place] at err

/-- **Source:** Eqs. (10.6)–(10.7) and Lemma 10.8.
**Statement:** After any number of radix-8 digits the error is at most four sevenths
of the current place.
**Proof:** Combine the exact quotient decoding and the certified radix-8 residual bound.
**Formalization:** The index of the divisor table is computed by the driver itself. -/
theorem div8_error (x d : Rat) (dl : 1/2 ≤ d) (dh : d < 1)
    (xl : 0 < x) (xh : x < 2*d) (j : Nat) :
    let q := (div8 x d j).value
    q - (4/7)*(8*(1/8)^j) ≤ x/d ∧ x/d ≤ q + (4/7)*(8*(1/8)^j) := by
  let s := div8 x d j
  have place : s.place = 8*(1/8)^j := by
    rw [show (1/8 : Rat) = (8 : Rat)⁻¹ by decide +kernel]
    exact divRun_place x 8 d _ j
  have pos := Rat.pow_nonneg (n := j) (show (0 : Rat) ≤ 1/8 by decide +kernel)
  have err := quotient_error x d (4/7) s (by grind) (by rw [place]; grind)
    (divRun_represents x 8 d (by decide +kernel) _ j) (div8_run_bound x d dl dh xl xh j)
  rwa [place] at err

end FormalArithmetic.SRT
