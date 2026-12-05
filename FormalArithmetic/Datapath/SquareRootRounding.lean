import FormalArithmetic.Datapath.SquareRootEstimate
import FormalArithmetic.Float.EncodeRounded
import FormalArithmetic.ISA.Arm

/-!
# Square-root guard and sticky bits

If a proposed root is just above the true square root, its square is
above the radicand as well. The residual records this comparison even
when the true root has no finite binary expansion. At the end of digit
selection, both the root prefix and its predecessor are available. If the residual is negative, the predecessor is the
truncated prefix. Otherwise the current prefix is the truncated prefix.
This follows by comparing the squares of the two adjacent grid points
with the radicand. An exact zero remainder means the root lands on the grid.

The binary16 and binary64 loops compute one extra bit below the retained
significand. They pass this guard bit to the rounder directly. The binary32
loop computes two extra bits. It discards the lower one and merges it
into sticky. A discarded one or a nonzero residual means the
guard is followed by further nonzero information.
-/

namespace FormalArithmetic.Datapath.SquareRoot

open FormalArithmetic.Float FormalArithmetic.SRT

/-- **Source:** Russinoff §20.3 and the iteration counts in the RAC function `fsqrt4`.
**Definition:** The number of radix-four decisions, including the setup decision.
**Rationale:** Each iteration advances the root by two binary positions.
**Formalization:** Binary16, binary32 and binary64 use six, thirteen and
twenty-seven decisions respectively. -/
def digitBudget : ISA.Arm.Precision → Nat
  | .half => 6
  | .single => 13
  | .double => 27

/-- **Source:** Russinoff §20.3, Lemma 20.9, `computeQ`.
**Definition:** The two adjacent rounder inputs with a guard bit, and sticky.
**Rationale:** A negative remainder selects the predecessor. A nonzero
remainder records information below the root prefix.
**Formalization:** The single-precision path drops an additional bit and ORs
it into sticky. The increment candidate includes that extra position before shifting. -/
def computeQ (fmt : ISA.Arm.Precision) (root : Int) (remainderNegative remainderNonzero : Bool) :
    Int × Int × Bool :=
  let low := if remainderNegative then root-1 else root
  if fmt == .single then
    (low/2, (low+4)/2, decide (low%2=1) || remainderNonzero)
  else
    (low, low+2, remainderNonzero)

private theorem normalized_shift_zero (x : Rat) (lo : 1/4 ≤ x) (hi : x < 1) :
    rootShift x = 0 := by
  have pos : 0 < x := by grind
  have e0 : binaryScale 0 = 1 := by decide +kernel
  have e1 : binaryScale (-1) = (1/2 : Rat) := by decide +kernel
  have e2 : binaryScale (-2) = (1/4 : Rat) := by decide +kernel
  by_cases h : x < 1/2
  · have e := exponent_of_interval (e := -2) pos (by rw [e2]; exact lo)
      (by change x < binaryScale (-1); rw [e1]; exact h)
    rw [rootShift,e]
    decide +kernel
  · have e := exponent_of_interval (e := -1) pos (by rw [e1]; grind)
      (by change x < binaryScale 0; rw [e0]; exact hi)
    rw [rootShift,e]
    decide +kernel

private theorem place_scale (n : Nat) : (1/4 : Rat)^n = binaryScale (-(2*(n : Int))) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ, ih, show -(2*((n+1 : Nat) : Int)) = -(2*(n : Int))+(-2) by omega,
      binaryScale_add, show binaryScale (-2) = (1/4 : Rat) by decide +kernel]

private theorem cmpEq {a b : Rat} : compareOfLessAndEq a b = .eq ↔ a = b :=
  compareOfLessAndEq_eq_eq (fun _ => Rat.le_refl) Rat.not_le

private theorem cmpGt {a b : Rat} : compareOfLessAndEq a b = .gt ↔ b < a :=
  compareOfLessAndEq_eq_gt Rat.le_antisymm (fun _ _ => by grind) Rat.not_le a b

private theorem square_lt {a b : Rat} (pos : 0 ≤ a) (h : a < b) : a*a < b*b :=
  Std.lt_of_le_of_lt (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt h) pos)
    (Rat.mul_lt_mul_of_pos_right h (Std.lt_of_le_of_lt pos h))

private theorem leDiv {a b c : Rat} (p : 0 < b) : c ≤ a/b ↔ c*b ≤ a := by
  rw [← Rat.not_lt, Rat.div_lt_iff p, Rat.not_lt]

private theorem divEq {a b c : Rat} (nz : b ≠ 0) : a/b = c ↔ a = c*b := by
  constructor
  · intro h
    have p := Rat.div_mul_cancel (a := a) nz
    rw [h] at p
    exact p.symm
  · intro h
    rw [h, Rat.mul_div_cancel nz]

private theorem floor_between (x : Rat) (n : Int) (lo : (n : Rat) ≤ x)
    (hi : x < ((n+1 : Int) : Rat)) : x.floor = n := by
  have lo := Rat.le_floor_iff.mpr lo
  have hi := Rat.floor_lt_iff.mpr hi
  omega

private theorem quarter_pow_le (n : Nat) : (1/4 : Rat)^n ≤ 1 := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    rw [Rat.pow_succ]
    have N : 0 ≤ (1/4 : Rat)^n := Rat.pow_nonneg (by decide +kernel)
    grind

/-- **Source:** Russinoff §20.3, Lemmas 20.7, 20.9 and 20.10.
**Statement:** The remainder sign selects the true truncated root and a
zero remainder detects whether the exact root lies on the retained grid.
**Proof:** The narrower quadratic residual bracket fits strictly between the
two squares adjacent to the current grid point. Chapter 7 transfers those
square comparisons to the guarded odd-root approximation.
**Formalization:** The truncated prefix uses the complete digit precision,
before the optional extra single-precision shift. -/
theorem truncateRoot_correct (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1)
    {n : Nat} {row : Fin 9} {s : State} (afterSetup : 0 < n)
    (reachable : Root4Reachable x n row s) (q : Int) (grid : s.value = (q : Rat)*s.place) :
    let y := rootApprox x (2*n) / s.place
    let t := if s.remainder < 0 then q-1 else q
    y.floor = t ∧ (y = (t : Rat) ↔ s.remainder = 0) := by
  obtain ⟨bound,qlo,_,_⟩ := root4_reachable_invariant x xl xh reachable
  obtain ⟨uEq,_,rep⟩ := root4_reachable_decodes reachable
  let u := s.place
  let y := rootApprox x (2*n)
  have xpos : 0 < x := by grind
  have ug : u = binaryScale (rootShift x - (2*n : Nat)) := by
    dsimp [u]
    rw [uEq,place_scale,normalized_shift_zero x xl xh]
    congr 1
    omega
  have up : 0 < u := ug ▸ binaryScale_pos _
  have uh : u ≤ 1/4 := by
    cases n with
    | zero => omega
    | succ n =>
      change s.place ≤ 1/4
      rw [uEq,Rat.pow_succ]
      have h := quarter_pow_le n
      grind
  have qtwo : 2 ≤ q := by
    have h : 1 ≤ q := by
      apply Decidable.byContradiction
      intro hn
      have c : (q : Rat) ≤ 0 := Rat.intCast_le_intCast.mpr (by omega)
      have h := Rat.mul_le_mul_of_nonneg_right c (Rat.le_of_lt up)
      grind
    apply Decidable.byContradiction
    intro hn
    have eq : q=1 := by omega
    subst q
    grind
  have cmp (k : Int) (nonneg : 0 ≤ k) :
      compareOfLessAndEq (((k : Rat)*u)*((k : Rat)*u)) x =
        compareOfLessAndEq ((k : Rat)*u) y := by
    have h := rootApprox_compare_grid x xpos (2*n) k.toNat
    change compareOfLessAndEq _ _ = compareOfLessAndEq _ _ at h
    rw [← ug, ← Rat.intCast_natCast, Int.toNat_of_nonneg nonneg] at h
    exact h
  obtain ⟨lower,upper⟩ := root_squared_bounds x (2/3) s rep (Rat.le_of_lt up) bound
  have leftSquare : (((q-1 : Int) : Rat)*u) * (((q-1 : Int) : Rat)*u) < x := by
    have a : 0 ≤ (((q-1 : Int) : Rat)*u) :=
      Rat.mul_nonneg (Rat.intCast_nonneg.mpr (by omega)) (Rat.le_of_lt up)
    have h : (((q-1 : Int) : Rat)*u) < s.value-(2/3)*u := by
      rw [Rat.intCast_sub,Rat.intCast_one]
      grind
    have sq := square_lt a h
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at lower
    exact Std.lt_of_lt_of_le sq lower
  have rightSquare : x < (((q+1 : Int) : Rat)*u) * (((q+1 : Int) : Rat)*u) := by
    have a : 0 ≤ s.value+(2/3)*u := by grind
    have h : s.value+(2/3)*u < (((q+1 : Int) : Rat)*u) := by
      rw [Rat.intCast_add,Rat.intCast_one]
      grind
    have sq := square_lt a h
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at upper
    exact Std.lt_of_le_of_lt upper sq
  have lb : (((q-1 : Int) : Rat)*u) < y := by
    rw [← compareOfLessAndEq_eq_lt, ← cmp (q-1) (by omega), compareOfLessAndEq_eq_lt]
    exact leftSquare
  have hb : y < (((q+1 : Int) : Rat)*u) := by
    rw [← cmpGt, ← cmp (q+1) (by omega), cmpGt]
    exact rightSquare
  have centerEq : y = (q : Rat)*u ↔ s.remainder = 0 := by
    rw [Eq.comm, ← cmpEq, ← cmp q (by omega), cmpEq]
    rw [show (q : Rat)*u = s.value from grid.symm]
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at rep
    constructor
    · intro eq
      have s0 : u*s.remainder=0 := by grind
      exact (Rat.mul_eq_zero.mp s0).resolve_left (Rat.ne_of_gt up)
    · intro eq
      grind
  have centerHi : s.remainder < 0 → y < (q : Rat)*u := by
    intro neg
    rw [← cmpGt, ← cmp q (by omega), cmpGt]
    rw [show (q : Rat)*u = s.value from grid.symm]
    have negative := Rat.mul_lt_mul_of_pos_left neg up
    rw [Rat.mul_zero] at negative
    simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at rep
    grind
  have centerLo : 0 ≤ s.remainder → (q : Rat)*u ≤ y := by
    intro nonneg
    by_cases eq : s.remainder = 0
    · rw [centerEq.mpr eq]
      exact Rat.le_refl
    · apply Rat.le_of_lt
      rw [← compareOfLessAndEq_eq_lt, ← cmp q (by omega), compareOfLessAndEq_eq_lt]
      rw [show (q : Rat)*u = s.value from grid.symm]
      have := Rat.mul_pos up (by grind : 0 < s.remainder)
      simp only [Rat.pow_succ,Rat.pow_zero,Rat.one_mul] at rep
      grind
  change (y/u).floor = (if s.remainder < 0 then q-1 else q) ∧ _
  by_cases neg : s.remainder < 0
  · rw [ite_eq_left neg]
    have l := (Rat.lt_div_iff up).mpr lb
    have h := (Rat.div_lt_iff up).mpr (centerHi neg)
    refine ⟨floor_between _ _ (Rat.le_of_lt l) (by simpa only [Int.sub_add_cancel] using h), ?_⟩
    grind
  · rw [ite_eq_right neg]
    have l := (leDiv up).mpr (centerLo (Rat.not_lt.mp neg))
    have h := (Rat.div_lt_iff up).mpr hb
    refine ⟨floor_between _ _ l h, ?_⟩
    rw [divEq (Rat.ne_of_gt up)]
    exact centerEq


private theorem guard_coarsen (y : Rat) (q d : Int) (hp : 0 < d) (fy : y.floor=q) :
    let z := y / (d : Rat)
    z.floor = q/d ∧ (z = (q/d : Int) ↔ y = (q : Rat) ∧ q%d = 0) := by
  let k := q / d
  let r := q % d
  have dr : 0 < (d : Rat) := Rat.intCast_lt_intCast.mpr hp
  have qr := Int.mul_ediv_add_emod q d
  have cast := congrArg (fun a : Int => (a : Rat)) qr
  rw [Rat.intCast_add,Rat.intCast_mul] at cast
  change (d : Rat)*(k : Rat)+(r : Rat)=(q : Rat) at cast
  have r0 : 0 ≤ (r : Rat) := Rat.intCast_nonneg.mpr (Int.emod_nonneg q (by omega))
  have r1 : (r : Rat)+1 ≤ (d : Rat) := by
    have p := Int.emod_lt_of_pos q hp
    have h := Rat.intCast_le_intCast.mpr (show q%d+1≤d by omega)
    simpa only [Rat.intCast_add,Rat.intCast_one] using h
  have yl := Rat.floor_le y
  have yh := Rat.lt_floor_add_one y
  rw [fy] at yl yh
  rw [Rat.intCast_add,Rat.intCast_one] at yh
  dsimp only
  constructor
  · refine floor_between _ _ ((leDiv dr).mpr ?_) ((Rat.div_lt_iff dr).mpr ?_)
    · change (k : Rat)*(d : Rat) ≤ y
      grind only
    · rw [Rat.intCast_add,Rat.intCast_one]
      change y < ((k : Rat)+1)*(d : Rat)
      grind only
  · rw [divEq (Rat.ne_of_gt dr)]
    change y = ((k : Rat)*(d : Rat)) ↔ y = (q : Rat) ∧ r = 0
    constructor
    · intro e
      have rr : (r : Rat) = 0 := by grind only
      exact ⟨by grind only, Rat.intCast_eq_zero_iff.mp rr⟩
    · rintro ⟨e,z⟩
      rw [z,Rat.intCast_zero,Rat.add_zero] at cast
      grind only

/-- **Source:** Russinoff §20.3, Lemma 20.11 and the normal path of `rounder`.
**Definition:** Select a guarded candidate and interpret its retained bits on
the target grid.
**Rationale:** The normal path increments by selecting the precomputed prefix.
**Formalization:** The low two bits of the truncated candidate give retained parity
and guard. Sticky is supplied by `computeQ`. -/
def roundComputed (mode : RoundingMode) (step : Rat) (trunc incremented : Int)
    (sticky : Bool) : Rounded :=
  let lsb := decide ((trunc/2)%2=1)
  let guard := decide (trunc%2=1)
  let chosen := if roundIncrement mode false lsb guard sticky then incremented else trunc
  ⟨((chosen/2 : Int) : Rat)*step, guard || sticky⟩

private theorem round_guard_correct (mode : RoundingMode) (step y : Rat) (trunc : Int)
    (sticky : Bool) (yPos : 0 ≤ y)
    (floorEq : (2*(y/step)).floor = trunc)
    (stickyEq : sticky = decide (2*(y/step) ≠ (trunc : Rat))) :
    roundComputed mode step trunc (trunc+2) sticky = roundGrid mode step y := by
  let z := y/step
  let k := trunc/2
  let b := trunc%2
  have parts := congrArg (fun a : Int => (a : Rat)) (Int.mul_ediv_add_emod trunc 2)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at parts
  change 2*(k : Rat)+(b : Rat)=(trunc : Rat) at parts
  have lo := Rat.floor_le (2*z)
  have hi := Rat.lt_floor_add_one (2*z)
  change (2*z).floor = trunc at floorEq
  rw [floorEq] at lo hi
  simp only [Rat.intCast_add,Rat.intCast_one] at hi
  have b0 : 0 ≤ b := Int.emod_nonneg trunc (by decide)
  have b2 : b < 2 := Int.emod_lt_of_pos trunc (by decide)
  have blo : 0 ≤ (b : Rat) := Rat.intCast_nonneg.mpr b0
  have bhi : (b : Rat) ≤ 1 := Rat.intCast_le_intCast.mpr (show b≤1 by omega)
  have kz : z.floor = k := by
    apply floor_between
    · grind only
    · simp only [Rat.intCast_add,Rat.intCast_one]
      grind only
  have tail : guardSticky (z-(k : Rat)) = (decide (b=1), sticky) := by
    change sticky = decide (2*z ≠ (trunc : Rat)) at stickyEq
    rcases (show b=0 ∨ b=1 by omega) with pb | pb
    · rw [pb,Rat.intCast_zero,Rat.add_zero] at parts
      have below : ¬(1/2 : Rat) ≤ z-(k : Rat) := by grind only
      have neq : (z-(k : Rat) ≠ 0) ↔ 2*z ≠ (trunc : Rat) := by grind only
      simp [guardSticky, pb, below, neq, stickyEq]
    · rw [pb,Rat.intCast_one] at parts
      have above : (1/2 : Rat) ≤ z-(k : Rat) := by grind only
      have neq : (z-(k : Rat) ≠ 1/2) ↔ 2*z ≠ (trunc : Rat) := by grind only
      simp [guardSticky, pb, above, neq, stickyEq]
  have noNeg : ¬y < 0 := Rat.not_lt.mpr yPos
  unfold roundGrid roundComputed
  simp only [noNeg, decide_false, Bool.false_eq_true, ite_false, ← show z = y/step from rfl, kz, tail]
  change
    (⟨(( (if roundIncrement mode false (decide (k%2=1)) (decide (b=1)) sticky
        then trunc+2 else trunc)/2 : Int) : Rat)*step, decide (b=1) || sticky⟩ : Rounded) =
    ⟨((k+(roundIncrement mode false (decide (k%2=1)) (decide (b=1)) sticky).toNat : Int) : Rat)*step,
      decide (b=1) || sticky⟩
  cases h : roundIncrement mode false (decide (k%2=1)) (decide (b=1)) sticky
  · simp [k]
  · have hq : (trunc+2)/2 = k+1 := by dsimp [k]; omega
    simp [hq]

/-- **Source:** Russinoff §20.3, Lemmas 20.9–20.11.
**Statement:** On a normalized radicand the precision-specific guard and sticky
path gives the rounded odd-root approximation, including its inexact bit.
**Proof:** Correct the final prefix by the residual sign. Coarsen the prefix and
merge the extra discarded bit into sticky in the single-precision case.
**Formalization:** Both candidate values and the inexact flag are verified for
each supported format and every modeled rounding mode. -/
theorem computeQ_round_correct (fmt : ISA.Arm.Precision) (mode : RoundingMode)
    (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1)
    {row : Fin 9} {s : State} (reachable : Root4Reachable x (digitBudget fmt) row s)
    (q : Int) (grid : s.value = (q : Rat)*s.place) :
    let p := fmt.format.precision
    let inputs := computeQ fmt q (decide (s.remainder<0)) (decide (s.remainder≠0))
    roundComputed mode (binaryScale (-(p : Int))) inputs.1 inputs.2.1 inputs.2.2 =
      roundPrecision mode p (rootApprox x (2*digitBudget fmt)) := by
  let n := digitBudget fmt
  let p := fmt.format.precision
  let y := rootApprox x (2*n)
  let step := binaryScale (-(p : Int))
  let t := if s.remainder<0 then q-1 else q
  let d : Int := if fmt == .single then 2 else 1
  have npos : 0 < n := by cases fmt <;> decide +kernel
  have yBounds := rootApprox_range x (by grind : 0 < x) (2*n) (by omega)
  have e := normalized_shift_zero x xl xh
  have yl : (1/2 : Rat) ≤ y := by
    simpa only [e,show binaryScale (0-1) = (1/2 : Rat) by decide +kernel] using yBounds.2.2.1
  have yh : y < 1 := by
    simpa only [e,show binaryScale 0 = (1 : Rat) by decide +kernel] using yBounds.2.2.2
  have ye : binaryExponent y = -1 :=
    exponent_of_interval (by grind) (by simpa only [show binaryScale (-1) = (1/2 : Rat) by decide +kernel] using yl)
      (by simpa only [show binaryScale (-1+1) = (1 : Rat) by decide +kernel] using yh)
  have place := (root4_reachable_decodes reachable).1
  have gp : s.place * (d : Rat) * 2 = step := by
    rw [place, place_scale]
    cases fmt <;> decide +kernel
  have gt : y/s.place/(d : Rat) = 2*(y/step) := by
    have nonzero : s.place ≠ 0 := by rw [place,place_scale]; exact Rat.ne_of_gt (binaryScale_pos _)
    have dnz : (d : Rat) ≠ 0 := by cases fmt <;> decide +kernel
    have stnz : step ≠ 0 := Rat.ne_of_gt (binaryScale_pos _)
    apply (divEq dnz).mpr
    apply (divEq nonzero).mpr
    have yy := (Rat.div_mul_cancel (a := y) stnz)
    rw [← gp] at yy
    grind only
  obtain ⟨ft,et⟩ := truncateRoot_correct x xl xh npos reachable q grid
  obtain ⟨cf,ce⟩ := guard_coarsen (y/s.place) t d (by cases fmt <;> decide +kernel) ft
  have f : (2*(y/step)).floor=t/d := by rw [← gt]; exact cf
  have se : (decide (t%d ≠ 0) || decide (s.remainder≠0)) =
      decide (2*(y/step) ≠ ((t/d : Int) : Rat)) := by
    rw [← gt]
    change y/s.place = (t : Rat) ↔ s.remainder = 0 at et
    by_cases a : t%d=0 <;> by_cases b : s.remainder=0 <;> simp [ce, et, a, b]
  have rp : roundPrecision mode p y = roundGrid mode step y := by
    rw [roundPrecision, ye, show (-1 : Int)+1-(p : Int) = -(p : Int) by omega]
  have cb : computeQ fmt q (decide (s.remainder<0)) (decide (s.remainder≠0)) =
      (t/d,t/d+2,decide (t%d ≠ 0) || decide (s.remainder≠0)) := by
    have a : decide (t%2 ≠ 0) = decide (t%2=1) := by
      have n := Int.emod_nonneg t (show (2 : Int) ≠ 0 by decide)
      have h := Int.emod_lt_of_pos t (show 0 < (2 : Int) by decide)
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    unfold computeQ
    simp only [decide_eq_true_eq]
    change (if fmt == .single then
      (t/2, (t+4)/2, decide (t%2=1) || decide (s.remainder≠0))
      else (t,t+2,decide (s.remainder≠0))) = _
    have inc : (t+4)/2=t/2+2 := by omega
    cases fmt
    · simp [d]
    · simp [d, a, inc]
    · simp [d]
  dsimp only
  rw [cb,rp]
  exact round_guard_correct mode step y _ _ (by grind) f se


private theorem cmpLe {a b : Rat} : compareOfLessAndEq a b ≠ .gt ↔ a ≤ b := by
  rw [← Rat.not_lt, ← cmpGt]

private theorem cmpMul (a b c : Rat) (pos : 0 < c) :
    compareOfLessAndEq (a*c) (b*c) = compareOfLessAndEq a b := by
  have eq : a*c = b*c ↔ a = b := by
    constructor
    · intro h
      simpa only [Rat.mul_div_cancel (Rat.ne_of_gt pos)] using congrArg (· / c) h
    · rintro rfl
      rfl
  simp only [compareOfLessAndEq,Rat.mul_lt_mul_right pos,eq]

/-- **Source:** Russinoff §7.3, Lemma 7.16, applied in §20.3.
**Statement:** Sufficiently precise odd-root approximations give the same
target rounding and inexact flag on a normalized radicand.
**Proof:** Each guard-grid boundary has the same comparison to the square-root
reference at either precision. Thus both approximations have equal truncated
guard indices and the same residual sticky bit.
**Formalization:** The internal precision is one higher than k or l, respectively. -/
theorem normalized_root_round_stable (mode : RoundingMode) (x : Rat)
    (lo : 1/4 ≤ x) (hi : x < 1) (p k l : Nat)
    (dk : p+1 ≤ k) (dl : p+1 ≤ l) :
    roundPrecision mode p (rootApprox x k) = roundPrecision mode p (rootApprox x l) := by
  let step := binaryScale (-(p : Int))
  let a := rootApprox x k
  let b := rootApprox x l
  let aa := 2*(a/step)
  let bb := 2*(b/step)
  have pos : 0 < step := binaryScale_pos _
  have xPos : 0 < x := by grind
  have e := normalized_shift_zero x lo hi
  have range (n : Nat) (nn : 0 < n) : (1/2 : Rat) ≤ rootApprox x n ∧ rootApprox x n < 1 := by
    have h := (rootApprox_range x xPos n nn).2.2
    simpa only [e,show binaryScale (0-1) = (1/2 : Rat) by decide +kernel,
      show binaryScale 0 = (1 : Rat) by decide +kernel] using h
  have aRange := range k (by omega)
  have bRange := range l (by omega)
  have ap : 0 ≤ a := by grind
  have bp : 0 ≤ b := by grind
  have onGrid (y : Rat) (bounds : (1/2 : Rat) ≤ y ∧ y < 1) :
      roundPrecision mode p y = roundGrid mode step y := by
    have ye : binaryExponent y = -1 :=
      exponent_of_interval (by grind)
        (by simpa only [show binaryScale (-1) = (1/2 : Rat) by decide +kernel] using bounds.1)
        (by simpa only [show binaryScale (-1+1) = (1 : Rat) by decide +kernel] using bounds.2)
    rw [roundPrecision,ye,show (-1 : Int)+1-(p : Int) = -(p : Int) by omega]
  have cmp (i : Int) (nn : 0 ≤ i) :
      compareOfLessAndEq (i : Rat) aa = compareOfLessAndEq (i : Rat) bb := by
    have ca := FormalArithmetic.Float.cut_root_compare x xPos p k i.toNat dk
    have cb := FormalArithmetic.Float.cut_root_compare x xPos p l i.toNat dl
    have h := ca.symm.trans cb
    rw [e,show (0-(p : Int)) = -(p : Int) by omega,
      ← Rat.intCast_natCast,Int.toNat_of_nonneg nn] at h
    have hh : 0 < step/2 := by
      rw [Rat.div_def]
      exact Rat.mul_pos pos (by decide +kernel)
    rw [← cmpMul (i : Rat) aa (step/2) hh, ← cmpMul (i : Rat) bb (step/2) hh]
    have af : aa*(step/2) = a := by
      have qa := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt pos)
      dsimp [aa]
      grind only
    have bf : bb*(step/2) = b := by
      have qb := Rat.div_mul_cancel (a := b) (Rat.ne_of_gt pos)
      dsimp [bb]
      grind only
    rw [af,bf]
    have cutEq : (i : Rat)*(step/2) = ((i : Rat)/2)*step := by
      simp only [Rat.div_def]
      grind only
    rw [cutEq]
    exact h
  let i := aa.floor
  have pi : 0 ≤ i := by
    apply Rat.le_floor_iff.mpr
    have an := (leDiv pos).mpr (show (0 : Rat)*step ≤ a by grind only)
    dsimp [aa]
    grind only
  have ai : (i : Rat) ≤ aa := Rat.floor_le _
  have aj : aa < ((i+1 : Int) : Rat) := Rat.lt_floor_add_one _
  have bi : (i : Rat) ≤ bb := by
    rw [← cmpLe, ← cmp i pi, cmpLe]
    exact ai
  have bj : bb < ((i+1 : Int) : Rat) := by
    rw [← cmpGt, ← cmp (i+1) (by omega), cmpGt]
    exact aj
  have bf : bb.floor=i := floor_between _ _ bi bj
  have equal : (i : Rat) = aa ↔ (i : Rat) = bb := by
    rw [← cmpEq, cmp i pi, cmpEq]
  let sticky := decide (aa ≠ (i : Rat))
  have se : sticky = decide (bb ≠ (i : Rat)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [sticky, decide_eq_true_eq]
    grind only
  rw [onGrid a aRange, onGrid b bRange]
  exact (round_guard_correct mode step a i sticky ap rfl rfl).symm.trans
    (round_guard_correct mode step b i sticky bp bf se)

/-- **Source:** Russinoff §20.3, Lemma 20.6, root scaling.
**Statement:** Restoring the square-root exponent commutes with computing the
odd-root approximation at every precision.
**Proof:** The matching even exponent shift cancels from the normalized trial root.
**Formalization:** The radicand starts in the normalized interval and is scaled by
the square of the stated binary power. -/
theorem rootApprox_restore_scale (x : Rat) (lo : 1/4 ≤ x) (hi : x < 1)
    (exp : Int) (n : Nat) :
    rootApprox (x*binaryScale (2*exp)) n = rootApprox x n * binaryScale exp := by
  have e := normalized_shift_zero x lo hi
  have good := binaryExponent_scale x (by grind) (2*exp)
  have shift : rootShift (x*binaryScale (2*exp)) = exp := by
    unfold rootShift at e ⊢
    rw [good]
    omega
  have bn : rootNormalized x = x := by
    rw [rootNormalized,e,show binaryScale 0 = (1 : Rat) by decide +kernel,Rat.one_mul]
    exact (divEq (by decide +kernel : (1 : Rat) ≠ 0)).mpr (by rw [Rat.mul_one])
  have bq : rootNormalized (x*binaryScale (2*exp)) = x := by
    rw [rootNormalized,shift,show 2*exp=exp+exp by omega,binaryScale_add,
      Rat.mul_div_cancel (Rat.ne_of_gt (Rat.mul_pos (binaryScale_pos _) (binaryScale_pos _)))]
  rw [rootApprox,rootApprox,bq,bn,shift,e]
  rw [show exp-(n : Int)-1 = (0-(n : Int)-1)+exp by omega,binaryScale_add,Rat.mul_assoc]

/-- **Source:** Russinoff §20.3, Lemma 20.11, scale-preserving rounding.
**Statement:** Restoring a positive root's exponent commutes with rounding and
preserves its inexact flag.
**Proof:** Select the shifted rounding grid and cancel the common scale in the
integer guard and sticky computation.
**Formalization:** The rounded rational is scaled and the status bit is copied. -/
theorem roundPrecision_restore_scale (mode : RoundingMode) (p : Int) (a : Rat)
    (pos : 0 < a) (exp : Int) :
    roundPrecision mode p (a*binaryScale exp) =
      ⟨(roundPrecision mode p a).value*binaryScale exp, (roundPrecision mode p a).inexact⟩ := by
  let step := binaryScale (binaryExponent a + 1-p)
  let scale := binaryScale exp
  have ep := binaryExponent_scale a (Rat.ne_of_gt pos) exp
  have sp : 0 < scale := binaryScale_pos _
  have tp : 0 < step := binaryScale_pos _
  have cancel : a*scale/(step*scale) = a/step := by
    apply (divEq (Rat.ne_of_gt (Rat.mul_pos tp sp))).mpr
    have R := Rat.div_mul_cancel (a := a) (Rat.ne_of_gt tp)
    grind only
  have apos : ¬a<0 := Rat.not_lt.mpr (Rat.le_of_lt pos)
  have prodpos : ¬a*scale<0 := Rat.not_lt.mpr (Rat.le_of_lt (Rat.mul_pos pos sp))
  unfold roundPrecision
  rw [ep,show binaryExponent a+exp+1-p = (binaryExponent a+1-p)+exp by omega,binaryScale_add]
  change roundGrid mode (step*scale) (a*scale) =
    ⟨(roundGrid mode step a).value*scale,(roundGrid mode step a).inexact⟩
  simp only [roundGrid,apos,prodpos,decide_false,Bool.false_eq_true,ite_false,cancel,Rat.mul_assoc]

end FormalArithmetic.Datapath.SquareRoot
