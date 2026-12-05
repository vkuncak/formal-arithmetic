import FormalArithmetic.SRT.RootSelection

/-!
# Radix-four square-root digit selection

A root table faces a moving target because each digit changes the
partial root. After two radix-4 digits, however, the root can move
only within a narrow interval. One stored row can serve that entire
interval. The four thresholds in Figure 10.4 distinguish five signed
digits. The row index is $16(Q-1/2)$ at the end of the second step,
giving nine rows from zero through eight. This matches the figure and
the text introducing it. The factor 64 printed in the hypotheses of
Lemma 10.15 would index outside the table.

The estimate is in thirty-seconds and the printed constants are in eighths.
An approximate adder may supply any estimate satisfying the two directed
comparison guarantees. The reference driver floors the exact scaled remainder.

## Set up the table row before the steady loop

The reference state starts at $Q_0=1$, so its first comparison uses
row eight. The first digit moves in quarters and the next in
sixteenths. Once the second digit is in place, the row named by
$Q_2=1/2+i/16$ is stored for all remaining digits.

The saved row names the reference value around which later partial
roots may move. For example, row one has anchor $9/16$, but the
exceptional threshold on its third digit imposes a tighter upper
bound on its subsequent partial roots. That tighter range is part of
`Root4RowValid`. The selector theorem `root4_admissible` checks the
boundaries in Figure 10.4, including its three exceptional cells.
The executable `root4` driver and `root4_squared_bounds` turn the
local checks into a bracket on the radicand for any number of
iterations (Russinoff §10.5, Lemma 10.15).
-/

namespace FormalArithmetic.SRT

private def root4Rows : Vector (Vector Int 4) 9 :=
  #v[#v[-12,-4,4,12], #v[-13,-4,4,13], #v[-15,-4,4,15],
     #v[-16,-6,6,16], #v[-18,-6,6,18], #v[-20,-6,8,20],
     #v[-20,-8,8,20], #v[-22,-8,8,22], #v[-24,-8,8,24]]

/-- **Source:** Chapter 10, §10.5, Figure 10.4.
**Definition:** Read one of nine threshold rows in thirty-seconds.
**Rationale:** Three exceptional cells depend on the iteration.
**Formalization:** Columns zero through three separate digits −1, 0, 1, and 2 from their predecessors. -/
def root4Threshold (row : Fin 9) (j col : Nat) : Int :=
  4 * match row.val, j, col with
  | 8, 0, 0 => -20
  | 0, 1, 0 => -11
  | 1, 2, 3 => 15
  | _, _, _ => (root4Rows[row].toArray[col]?).getD 0

/-- **Source:** Chapter 10, §10.5, Lemma 10.15.
**Definition:** Select the greatest accepted signed digit in the stored row.
**Rationale:** Taking the upper digit at equality fixes all threshold ties.
**Formalization:** The default output is minus two. -/
def root4Digit (row : Fin 9) (j : Nat) (A : Int) : Int :=
  -2 + (selectIndex (root4Threshold row j) A 4 : Nat)

private def center (b : Fin 9) : Rat := 1/2 + (b.val : Rat)/16
private def left (b : Fin 9) : Rat := max (1/2) (center b - 1/24)
private def right (b : Fin 9) : Rat := if b.val = 1 then 113/192 else min 1 (center b + 1/24)
private def lowerEdge (q u : Rat) (i : Fin 4) : Rat :=
  32 * (2 * ((i.val : Rat)-1-2/3) * q + ((i.val : Rat)-1-2/3)^2 * (u/4)) + 1
private def upperEdge (q u : Rat) (i : Fin 4) : Rat :=
  32 * (2 * ((i.val : Rat)-2+2/3) * q + ((i.val : Rat)-2+2/3)^2 * (u/4))

private def fits (q u : Rat) (i : Fin 4) (m : Int) : Prop :=
  lowerEdge q u i ≤ m ∧ (m : Rat) ≤ upperEdge q u i
private instance (q u : Rat) (i : Fin 4) (m : Int) : Decidable (fits q u i m) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 10000 in
private theorem tableStart : ∀ i : Fin 4,
    (i.val ≠ 3 → lowerEdge 1 1 i ≤ root4Threshold 8 0 i) ∧
    ((root4Threshold 8 0 i : Int) : Rat) ≤ upperEdge 1 1 i := by decide +kernel

set_option maxRecDepth 10000 in
private theorem tableOne : ∀ b : Fin 9, b.val = 0 ∨ b.val = 4 ∨ b.val = 8 → ∀ i : Fin 4,
    fits (center b) (1/4) i (root4Threshold b 1 i) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem tableTwo : ∀ b : Fin 9, ∀ i : Fin 4,
    fits (center b) (1/16) i (root4Threshold b 2 i) := by decide +kernel

set_option maxRecDepth 10000 in
private theorem tableTail : ∀ b : Fin 9, ∀ i : Fin 4,
    (fits (left b) 0 i (root4Threshold b 3 i) ∧ fits (right b) 0 i (root4Threshold b 3 i)) ∧
    (fits (left b) (1/64) i (root4Threshold b 3 i) ∧ fits (right b) (1/64) i (root4Threshold b 3 i)) := by
  decide +kernel

private theorem affine_bound (a b x lo hi c : Rat) (xl : lo ≤ x) (xh : x ≤ hi)
    (hl : a*lo+b ≤ c) (hh : a*hi+b ≤ c) : a*x+b ≤ c := by
  obtain ⟨_, h⟩ := linear_on_bin a lo hi x (min (a*lo) (a*hi)) (c-b) xl xh
    (by grind) (by grind) (by grind) (by grind)
  grind

private theorem fits_bin (b : Fin 9) (i : Fin 4) {q u : Rat}
    (ql : left b ≤ q) (qh : q ≤ right b) (ul : 0 ≤ u) (uh : u ≤ 1/64) :
    fits q u i (root4Threshold b 3 i) := by
  have lo {x : Rat} (bound : left b ≤ x) (hbound : x ≤ right b) {t : Rat}
      (a : fits (left b) t i (root4Threshold b 3 i)) (c : fits (right b) t i (root4Threshold b 3 i)) :
      fits x t i (root4Threshold b 3 i) := by
    obtain ⟨al, au⟩ := a
    obtain ⟨cl, cu⟩ := c
    dsimp [lowerEdge, upperEdge] at al au cl cu
    constructor
    · dsimp [lowerEdge]
      let z := (i.val : Rat)-1-2/3
      have h := affine_bound (64*z) (8*z^2*t+1) x _ _ (root4Threshold b 3 i) bound hbound
        (by dsimp [z]; grind) (by dsimp [z]; grind)
      dsimp [z] at h
      grind
    · dsimp [upperEdge]
      let z := (i.val : Rat)-2+2/3
      have h := affine_bound (-64*z) (-8*z^2*t) x _ _ (-((root4Threshold b 3 i : Int) : Rat)) bound hbound
        (by dsimp [z]; grind) (by dsimp [z]; grind)
      dsimp [z] at h
      grind
  obtain ⟨⟨a,b'⟩,⟨c,d⟩⟩ := tableTail b i
  obtain ⟨_,hu⟩ := lo ql qh a b'
  obtain ⟨hl,_⟩ := lo ql qh c d
  dsimp [lowerEdge,upperEdge] at hl hu
  constructor
  · let z := (i.val : Rat)-1-2/3
    have h := Rat.mul_le_mul_of_nonneg_left uh (Lean.Grind.OrderedRing.sq_nonneg (a := z))
    dsimp [z] at h
    dsimp [lowerEdge]
    grind
  · let z := (i.val : Rat)-2+2/3
    have h := Rat.mul_le_mul_of_nonneg_left ul (Lean.Grind.OrderedRing.sq_nonneg (a := z))
    dsimp [z] at h
    dsimp [upperEdge]
    grind

/-- **Source:** Figure 10.4 and Lemma 10.15.
**Definition:** The root and place ranges that justify the row at each stage.
**Rationale:** After the second digit the row is fixed while the root still moves by a bounded tail.
**Formalization:** The exceptional upper limit for row one is 113/192 from the third digit onward. -/
def Root4RowValid (b : Fin 9) (j : Nat) (s : State) : Prop :=
  match j with
  | 0 => b.val = 8 ∧ s.value = 1 ∧ s.place = 1 ∧ s.remainder ≤ 0
  | 1 => (b.val = 0 ∨ b.val = 4 ∨ b.val = 8) ∧ s.value = center b ∧ s.place = 1/4
  | 2 => s.value = center b ∧ s.place = 1/16
  | _+3 => left b ≤ s.value ∧ s.value ≤ right b ∧ 0 ≤ s.place ∧ s.place ≤ 1/64

/-- **Source:** Chapter 10, §10.5, Figure 10.4 and Lemma 10.15.
**Statement:** Every row-valid input and estimate satisfying the directed comparisons selects an admissible root digit.
**Proof:** Check all early cells and every corner of each later root/position rectangle, then use the outer residual edges.
**Formalization:** The uncertainty is one thirty-second of the shifted remainder in the accepted direction. -/
theorem root4_admissible (b : Fin 9) (j : Nat) (s : State) (A : Int)
    (h : Root4RowValid b j s) (bound : RootBound (2/3) s)
    (hit : ∀ i < 4, root4Threshold b j i ≤ A → ((root4Threshold b j i : Int) : Rat)-1 ≤ 128*s.remainder)
    (miss : ∀ i < 4, ¬root4Threshold b j i ≤ A → 128*s.remainder ≤ ((root4Threshold b j i : Int) : Rat)) :
    RootAdmissible 4 (2/3) s (root4Digit b j A) := by
  obtain ⟨l,r⟩ := root_outer_edges 4 (2/3) 2 s (by decide +kernel) (by decide +kernel) bound
  have cells (i : Fin 4) :
      (root4Threshold b j i ≤ A → lowerEdge s.value s.place i ≤ root4Threshold b j i) ∧
      ((root4Threshold b j i : Int) : Rat) ≤ upperEdge s.value s.place i := by
    match j with
    | 0 =>
      obtain ⟨hb, hq, hu, hr⟩ := h
      have hbeq : b = 8 := Fin.ext hb
      subst b
      rw [hq, hu]
      refine ⟨fun accept => (tableStart i).1 ?_, (tableStart i).2⟩
      intro bad
      have eq : i = 3 := Fin.ext bad
      subst i
      have hh := hit 3 (by decide) accept
      have zn : ((root4Threshold 8 0 3 : Int) : Rat) = 96 := by decide +kernel
      grind
    | 1 =>
      obtain ⟨hb, hq, hu⟩ := h
      obtain ⟨l,r⟩ := tableOne b hb i
      exact ⟨fun _ => hq ▸ hu ▸ l, hq ▸ hu ▸ r⟩
    | 2 =>
      obtain ⟨hq, hu⟩ := h
      obtain ⟨l,r⟩ := tableTwo b i
      exact ⟨fun _ => hq ▸ hu ▸ l, hq ▸ hu ▸ r⟩
    | n+3 =>
      have heq : root4Threshold b (n+3) i = root4Threshold b 3 i := by
        unfold root4Threshold
        split <;> split <;> simp_all <;> omega
      obtain ⟨ql,qh,ul,uh⟩ := h
      obtain ⟨l,r⟩ := fits_bin b i ql qh ul uh
      rw [heq]
      exact ⟨fun _ => l,r⟩
  apply root_select_admissible _ A 4 (2/3) 32 1 s (-2) 4 (by decide +kernel)
    (by grind) (by grind) (fun i hi ha => by have := hit i hi ha; grind)
    (fun i hi ha => by have := miss i hi ha; grind)
  · intro i hi ha
    have hh := (cells ⟨i,hi⟩).1 ha
    dsimp [lowerEdge,rootEdge] at *
    grind
  · intro i hi _
    have hh := (cells ⟨i,hi⟩).2
    dsimp [upperEdge,rootEdge] at *
    grind

private def nextRow (row : Fin 9) (j : Nat) (k : Int) : Fin 9 :=
  if j = 0 then Fin.ofNat 9 (8+4*k).toNat
  else if j = 1 then Fin.ofNat 9 ((row.val : Int) + k).toNat
  else row

private structure Registers where
  s : State
  row : Fin 9

private def advanceEstimate (j : Nat) (w : Registers) (A : Int) : Registers :=
  let k := root4Digit w.row j A
  ⟨rootStep 4 w.s k, nextRow w.row j k⟩

private def advance (j : Nat) (w : Registers) : Registers :=
  advanceEstimate j w (128*w.s.remainder).floor

private def registers (x : Rat) : Nat → Registers
  | 0 => ⟨rootInit x, 8⟩
  | j+1 => advance j (registers x j)

/-- **Source:** §10.5, Figure 10.4 and Lemma 10.15.
**Definition:** Run the table-selected radix-four square root for a specified number of digits.
**Rationale:** The first two digits determine the row, which subsequent steps reuse.
**Formalization:** Obtain the comparison estimate by flooring 128 times the residual. -/
def root4 (x : Rat) (j : Nat) : State := (registers x j).s

/-!
## Checking the first three digits

Each choice restricts the radicand to a half-open interval. For a threshold
$m$ in integer estimate units, the cut in radicand coordinates is
$Q^2 + um/128$. Intersect each possible child interval with its parent.
At depth three there are 125 possible digit strings. For each nonempty
interval the kernel checks the squared bounds and the tighter row-one
limit. No sampling of the radicand is required.

For $351/1024$, the first three digits are $-2,1,1$. They give the
successive roots $1/2$, $9/16$, and $37/64$. The last digit already uses
the exceptional positive threshold of row one. Its later upper envelope
is $37/64+(2/3)/64=113/192$.

The numbers at the third comparison show why the exceptional cell
matters. With $Q_2=9/16$ and $u_2=1/16$, the residual is $27/64$ and the
integer estimate is $54$. The usual threshold for taking digit two in
row one is $52$, in the estimate's integer units. At this iteration
`root4Threshold` raises it to $60$. The estimate then selects digit
one and leaves the partial root in the tighter range.

```lean
import FormalArithmetic.SRT.Root4
#eval (FormalArithmetic.SRT.root4 (351/1024) 3).value
```
-/

private structure Box where
  low : Rat
  high : Rat
  q : Rat
  u : Rat
  row : Fin 9

private def initialBox : Box := ⟨1/4,1,1,1,8⟩
private def cut (t : Box) (j i : Nat) : Rat :=
  t.q^2 + t.u * (root4Threshold t.row j i : Rat) / 128

private def childBox (t : Box) (j : Nat) (d : Fin 5) (err : Rat := 0) : Box :=
  let k : Int := -2 + d.val
  ⟨if d.val = 0 then t.low else max t.low (cut t j (d.val-1) - t.u*err/128),
   if d.val = 4 then t.high else min t.high (cut t j d.val),
   t.q + t.u / 4 * k, t.u/4, nextRow t.row j k⟩

private def agrees (x : Rat) (w : Registers) (t : Box) : Prop :=
  w.row = t.row ∧ w.s.value = t.q ∧ w.s.place = t.u ∧
  w.s.value^2 + w.s.place*w.s.remainder = x ∧ t.low ≤ x ∧ x < t.high

private theorem select_neighbours (m : Nat → Int) (A : Int) (n : Nat) :
    let v := selectIndex m A n
    (0 < v → m (v-1) ≤ A) ∧ (v < n → A < m v) := by
  induction n with
  | zero => dsimp [selectIndex]; omega
  | succ n ih =>
    dsimp only
    rw [selectIndex]
    split
    next h => constructor <;> intro hn <;> simp_all
    next h =>
      have hv := selectIndex_le m A n
      refine ⟨ih.1, fun _ => ?_⟩
      by_cases he : selectIndex m A n = n
      · rw [he]; omega
      · exact ih.2 (by omega)

private theorem agrees_estimate (x : Rat) (w : Registers) (t : Box) (j : Nat)
    (h : agrees x w t) (hp : 0 < t.u) (A : Int) (err : Rat)
    (hit : ∀ i < 4, root4Threshold w.row j i ≤ A →
      (root4Threshold w.row j i : Rat)-err ≤ 128*w.s.remainder)
    (miss : ∀ i < 4, A < root4Threshold w.row j i →
      128*w.s.remainder < (root4Threshold w.row j i : Rat)) :
    ∃ d : Fin 5, agrees x (advanceEstimate j w A) (childBox t j d err) := by
  obtain ⟨hr,hq,hu,hs,hl,hh⟩ := h
  let v := selectIndex (root4Threshold t.row j) A 4
  let d : Fin 5 := ⟨v, by have := selectIndex_le (root4Threshold t.row j) A 4; dsimp [v]; omega⟩
  let k : Int := -2 + d.val
  have edges := select_neighbours (root4Threshold t.row j) A 4
  change (0 < v → _) ∧ (v < 4 → _) at edges
  have liftL {i : Nat} (small : i < 4) (hm : root4Threshold t.row j i ≤ A) :
      t.q^2 + t.u*(root4Threshold t.row j i : Rat)/128 - t.u*err/128 ≤ x := by
    have c := hit i small (hr ▸ hm)
    rw [hr] at c
    have z := Rat.mul_le_mul_of_nonneg_left c (Rat.le_of_lt hp)
    grind
  have liftH {i : Nat} (small : i < 4) (hm : A < root4Threshold t.row j i) :
      x < t.q^2 + t.u*(root4Threshold t.row j i : Rat)/128 := by
    have c := miss i small (hr ▸ hm)
    rw [hr] at c
    have z := Rat.mul_lt_mul_of_pos_left c hp
    grind
  have rep := rootStep_represents 4 (by decide +kernel) w.s k
  refine ⟨d, ?_⟩
  dsimp only [agrees, advanceEstimate, childBox]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [hr, rootStep, hq, hu] at rep ⊢
  refine ⟨by trivial,by trivial,by trivial,by grind,?_,?_⟩
  · split
    · exact hl
    next h =>
      have c := liftL (i := d.val-1) (by have := d.isLt; omega) (edges.1 (by change 0 < d.val; omega))
      dsimp [cut]
      change t.q^2+t.u*↑(root4Threshold t.row j (d.val-1))/128 - t.u*err/128 ≤ x at c
      grind
  · split
    · exact hh
    next h =>
      have c := liftH (i := d.val) (by have := d.isLt; omega) (edges.2 (by change d.val < 4; have := d.isLt; omega))
      dsimp [cut]
      change x < t.q^2 + t.u*↑(root4Threshold t.row j d.val)/128 at c
      grind

private theorem agrees_step (x : Rat) (w : Registers) (t : Box) (j : Nat)
    (h : agrees x w t) (hp : 0 < t.u) :
    ∃ d : Fin 5, agrees x (advance j w) (childBox t j d) :=
  agrees_estimate x w t j h hp _ 0
    (fun _ _ hit => by have c := Rat.le_floor_iff.mp hit; grind only)
    (fun _ _ miss => Rat.floor_lt_iff.mp miss)

private def boxSound (t : Box) : Prop :=
  t.low < t.high → (1/2 ≤ t.q ∧ t.q ≤ 1) ∧
    (t.q-(2/3)*t.u)^2 ≤ t.low ∧ t.high ≤ (t.q+(2/3)*t.u)^2
private instance (t : Box) : Decidable (boxSound t) := inferInstanceAs (Decidable (_ → _ ∧ _ ∧ _))

private def tailMax (b : Fin 9) : Rat := if b.val = 1 then 113/192 else center b + 1/24
private def seedSound (t : Box) : Prop :=
  boxSound t ∧ (t.low < t.high →
    center t.row - 1/24 ≤ t.q - (2/3)*t.u ∧
    t.q + (2/3)*t.u ≤ tailMax t.row ∧
    t.q-1/2 = ((64*(t.q-1/2)).floor : Rat)*t.u ∧
    1-t.q = ((64*(1-t.q)).floor : Rat)*t.u)
private instance (t : Box) : Decidable (seedSound t) := inferInstanceAs (Decidable (_ ∧ (_ → _ ∧ _ ∧ _ ∧ _)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem startup_certificate :
    (∀ a : Fin 5, boxSound (childBox initialBox 0 a)) ∧
    (∀ a b : Fin 5, boxSound (childBox (childBox initialBox 0 a) 1 b)) ∧
    (∀ a b c : Fin 5, seedSound (childBox (childBox (childBox initialBox 0 a) 1 b) 2 c)) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem truncated_startup_certificate :
    (∀ a b : Fin 5, boxSound (childBox (childBox initialBox 0 a) 1 b 1)) ∧
    (∀ a b c : Fin 5, seedSound (childBox (childBox (childBox initialBox 0 a) 1 b 1) 2 c 1)) := by
  decide +kernel

private theorem warmup (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) :
    ∃ a b c : Fin 5,
      agrees x (registers x 1) (childBox initialBox 0 a) ∧
      agrees x (registers x 2) (childBox (childBox initialBox 0 a) 1 b) ∧
      agrees x (registers x 3) (childBox (childBox (childBox initialBox 0 a) 1 b) 2 c) := by
  have init : agrees x (registers x 0) initialBox :=
    ⟨rfl,rfl,rfl,by dsimp [initialBox, registers, rootInit]; grind,xl,xh⟩
  obtain ⟨a, ha⟩ := agrees_step x _ _ 0 init (by decide +kernel)
  obtain ⟨b, hb⟩ := agrees_step x _ _ 1 ha (by change (0 : Rat) < 1/4; decide +kernel)
  obtain ⟨c, hc⟩ := agrees_step x _ _ 2 hb (by change (0 : Rat) < 1/4/4; decide +kernel)
  exact ⟨a,b,c,ha,hb,hc⟩

private theorem box_bound {x : Rat} {w : Registers} {t : Box}
    (a : agrees x w t) (c : boxSound t) (hp : 0 < t.u) :
    RootBound (2/3) w.s ∧ 1/2 ≤ w.s.value ∧ w.s.value ≤ 1 := by
  obtain ⟨_,hq,hu,he,hl,hh⟩ := a
  obtain ⟨⟨l,r⟩,L,H⟩ := c (by grind)
  rw [← hq, ← hu] at L H
  have pos : 0 < w.s.place := hu ▸ hp
  refine ⟨⟨?_,?_⟩,hq ▸ l,hq ▸ r⟩
  · apply Rat.le_of_mul_le_mul_left (c := w.s.place) _ pos
    grind
  · apply Rat.le_of_mul_le_mul_left (c := w.s.place) _ pos
    grind

private def Grid (s : State) : Prop := ∃ l h : Int,
  s.value - 1/2 = (l : Rat)*s.place ∧ 1-s.value = (h : Rat)*s.place

private theorem grid_step (s : State) (k : Int) (g : Grid s) : Grid (rootStep 4 s k) := by
  obtain ⟨l,h,hl,hh⟩ := g
  refine ⟨4*l+k, 4*h-k, ?_, ?_⟩ <;> dsimp [rootStep] <;>
    simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat] <;> grind

private theorem bounded_grid_range (x : Rat) (s : State) (xl : 1/4 ≤ x) (xh : x < 1)
    (rep : s.value^2 + s.place*s.remainder = x) (b : RootBound (2/3) s)
    (hp : 0 < s.place) (qp : 0 ≤ s.value) (g : Grid s) : 1/2 ≤ s.value ∧ s.value ≤ 1 := by
  obtain ⟨l,h,hl,hh⟩ := g
  obtain ⟨bl,bh⟩ := root_squared_bounds x (2/3) s rep (Rat.le_of_lt hp) b
  have gap (n : Int) (hn : (n : Rat) * s.place < 0) : (n : Rat)*s.place ≤ -s.place := by
    have ht : (n : Rat)*s.place < (0 : Rat)*s.place := by grind
    have neg : n < 0 := Rat.intCast_neg_iff.mp ((Rat.mul_lt_mul_right hp).mp ht)
    have q := Rat.intCast_le_intCast.mpr (show n ≤ -1 by omega)
    have := Rat.mul_le_mul_of_nonneg_right q (Rat.le_of_lt hp)
    simp only [Rat.intCast_neg, Rat.intCast_one] at this
    grind
  constructor
  · apply Decidable.byContradiction
    intro hn
    have G := gap l (by grind)
    have low : 0 < 1/2 - (s.value + (2/3)*s.place) := by grind
    have high : 0 < 1/2 + (s.value + (2/3)*s.place) := by grind
    have := Rat.mul_pos low high
    grind
  · apply Decidable.byContradiction
    intro hn
    have G := gap h (by grind)
    have low : 0 < (s.value - (2/3)*s.place)-1 := by grind
    have high : 0 < (s.value - (2/3)*s.place)+1 := by grind
    have := Rat.mul_pos low high
    grind

private structure Stable (x : Rat) (w : Registers) : Prop where
  grid : Grid w.s
  bound : RootBound (2/3) w.s
  positive : 0 < w.s.place
  small : w.s.place ≤ 1/64
  rangelo : 1/2 ≤ w.s.value
  rangehi : w.s.value ≤ 1
  rep : w.s.value^2+w.s.place*w.s.remainder = x
  low : center w.row - 1/24 ≤ w.s.value - (2/3)*w.s.place
  high : w.s.value + (2/3)*w.s.place ≤ tailMax w.row

private theorem seed_of_box {x : Rat} {w : Registers} {t : Box}
    (h : agrees x w t) (u : t.u = 1/64) (cs : seedSound t) : Stable x w := by
  obtain ⟨hb,lo,hi⟩ := box_bound h cs.1 (by rw [u]; decide +kernel)
  obtain ⟨hr,hq,hu,he,hl,hh⟩ := h
  obtain ⟨al,ah,lg,hg⟩ := cs.2 (by grind)
  exact ⟨⟨_,_,by rw [hq,hu]; exact lg,by rw [hq,hu]; exact hg⟩,hb,by rw [hu,u]; decide +kernel,
    by rw [hu,u]; exact Rat.le_refl,lo,hi,he,by rw [hr,hq,hu]; exact al,by rw [hr,hq,hu]; exact ah⟩

private theorem seed_stable (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) : Stable x (registers x 3) := by
  obtain ⟨a,b,c,_,_,h⟩ := warmup x xl xh
  let t := childBox (childBox (childBox initialBox 0 a) 1 b) 2 c
  let w := registers x 3
  change agrees x w t at h
  have u : t.u = 1/64 := by change (1/4/4/4 : Rat) = 1/64; decide +kernel
  exact seed_of_box h u (startup_certificate.2.2 a b c)

private theorem valid_stable {x : Rat} {w : Registers} (h : Stable x w) (n : Nat) :
    Root4RowValid w.row (n+3) w.s := by
  have ql : left w.row ≤ w.s.value := by
    have := h.low
    have := h.rangelo
    have := h.positive
    dsimp [left]
    grind
  have qh : w.s.value ≤ right w.row := by
    have H := h.high
    have := h.rangehi
    have := h.positive
    dsimp [right,tailMax] at *
    split <;> grind
  exact ⟨ql,qh,Rat.le_of_lt h.positive,h.small⟩

private theorem persist_estimate (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (n : Nat)
    (w : Registers) (h : Stable x w) (A : Int)
    (hit : ∀ i < 4, root4Threshold w.row (n+3) i ≤ A →
      (root4Threshold w.row (n+3) i : Rat)-1 ≤ 128*w.s.remainder)
    (miss : ∀ i < 4, ¬root4Threshold w.row (n+3) i ≤ A →
      128*w.s.remainder ≤ (root4Threshold w.row (n+3) i : Rat)) :
    Stable x (advanceEstimate (n+3) w A) := by
  let k := root4Digit w.row (n+3) A
  let t := rootStep 4 w.s k
  have row : nextRow w.row (n+3) k = w.row := by simp [nextRow]
  have adm := root4_admissible w.row (n+3) w.s A (valid_stable h n) h.bound hit miss
  have B := rootStep_bound 4 (2/3) w.s k adm
  have G := grid_step w.s k h.grid
  have E := (rootStep_represents 4 (by decide +kernel) w.s k).trans h.rep
  have K : -2 ≤ k ∧ k ≤ 2 := by
    have := selectIndex_le (root4Threshold w.row (n+3)) A 4
    dsimp [k,root4Digit]
    omega
  have low := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr K.1) (Rat.le_of_lt h.positive)
  have high := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr K.2) (Rat.le_of_lt h.positive)
  change w.s.place * (-2 : Rat) ≤ w.s.place * (k : Rat) at low
  change w.s.place * (k : Rat) ≤ w.s.place * 2 at high
  have tp : 0 < t.place := by have := h.positive; change 0 < w.s.place / 4; grind
  have tv : 0 ≤ t.value := by
    have := h.small
    have := h.rangelo
    change 0 ≤ w.s.value + (w.s.place/4)*(k : Rat)
    grind
  obtain ⟨L,H⟩ := bounded_grid_range x t xl xh E B tp tv G
  change Stable x ⟨t,nextRow w.row (n+3) k⟩
  rw [row]
  refine ⟨G,B,tp,?_,L,H,E,?_,?_⟩
  · have := h.small
    change w.s.place/4 ≤ 1/64
    grind
  · have := h.low
    change center w.row - 1/24 ≤ w.s.value + (w.s.place/4)*(k : Rat) - (2/3)*(w.s.place/4)
    grind
  · have := h.high
    change w.s.value + (w.s.place/4)*(k : Rat) + (2/3)*(w.s.place/4) ≤ tailMax w.row
    grind

private theorem persist (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (n : Nat)
    (w : Registers) (h : Stable x w) : Stable x (advance (n+3) w) :=
  persist_estimate x xl xh n w h _
    (fun _ _ hit => by have c := Rat.le_floor_iff.mp hit; grind only)
    (fun i _ miss => (floor_hit_miss _ (root4Threshold w.row (n+3) i)).2 miss)

private theorem stable (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (n : Nat) : Stable x (registers x (n+3)) := by
  induction n with
  | zero => exact seed_stable x xl xh
  | succ n ih => exact persist x xl xh n _ ih

/-- **Source:** Chapter 10, §10.5, Lemma 10.15.
**Statement:** The actual table, including its row memory, keeps every partial root in the normalized interval and preserves the quadratic residual bounds.
**Proof:** Check the first three digits by exact radicand intervals and propagate the certified row envelope for every subsequent digit.
**Formalization:** The input may be any rational between one quarter inclusive and one exclusive. -/
theorem root4_run_bound (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (j : Nat) :
    RootBound (2/3) (root4 x j) ∧ 1/2 ≤ (root4 x j).value ∧ (root4 x j).value ≤ 1 := by
  match j with
  | 0 => dsimp [RootBound,root4,registers,rootInit]; grind
  | 1 =>
    obtain ⟨a,_,_,h,_,_⟩ := warmup x xl xh
    exact box_bound h (startup_certificate.1 a) (by change (0 : Rat) < 1/4; decide +kernel)
  | 2 =>
    obtain ⟨a,b,_,_,h,_⟩ := warmup x xl xh
    exact box_bound h (startup_certificate.2.1 a b) (by change (0 : Rat) < 1/4/4; decide +kernel)
  | n+3 =>
    have h := stable x xl xh n
    exact ⟨h.bound,h.rangelo,h.rangehi⟩

/-- **Source:** Chapter 10, Lemmas 10.9 and 10.15.
**Statement:** The returned approximation and scaled remainder reconstruct the exact radicand.
**Proof:** Induct on the digit count using the square recurrence identity.
**Formalization:** The stage-dependent digit and stored row do not affect decoding. -/
theorem root4_represents (x : Rat) (j : Nat) :
    (root4 x j).value^2+(root4 x j).place*(root4 x j).remainder = x := by
  induction j with
  | zero => dsimp [root4,registers,rootInit]; grind
  | succ j ih => exact (rootStep_represents 4 (by decide +kernel) _ _).trans ih

/-- **Source:** Chapter 10, Eq. (10.15).
**Statement:** The place of the partial root after j digits is four to the power minus j.
**Proof:** Each radix-four step divides the place by four.
**Formalization:** Write the place as a natural power of the rational one quarter. -/
theorem root4_place (x : Rat) (j : Nat) : (root4 x j).place = (1/4)^j := by
  induction j with
  | zero => simp [root4, registers, rootInit]
  | succ j ih =>
    change (root4 x j).place / 4 = _
    rw [ih,Rat.pow_succ]
    grind

/-- **Source:** Chapter 10, Lemmas 10.10 and 10.15.
**Statement:** The computed root brackets the radicand by squaring its endpoints after any digit count.
**Proof:** Combine the exact decoding and the preserved residual bounds with the shrinking place.
**Formalization:** Each endpoint differs from the partial root by two thirds of four to the power minus j. -/
theorem root4_squared_bounds (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1) (j : Nat) :
    ((root4 x j).value-(2/3)*(1/4)^j)^2 ≤ x ∧ x ≤ ((root4 x j).value+(2/3)*(1/4)^j)^2 := by
  have p := root4_place x j
  have bound := root_squared_bounds x (2/3) (root4 x j) (root4_represents x j)
    (by rw [p]; exact Rat.pow_nonneg (by decide +kernel)) (root4_run_bound x xl xh j).1
  rwa [p] at bound

/-- **Source:** Russinoff, §10.5, Figure 10.4 and Lemma 10.15.
**Definition:** Expose the saved row at the digit boundary, including row eight at reset.
**Rationale:** A cycle model needs the table row as well as the numerical state.
**Formalization:** Read the row from the reference digit driver. -/
def root4Row (x : Rat) (j : Nat) : Fin 9 := (registers x j).row

/-- **Source:** Russinoff, §10.5, Figure 10.4 and Lemma 10.15.
**Definition:** Compute the saved row from the old row and selected digit.
After the first pair of digits the row stays fixed.
**Rationale:** The startup digits choose the row for the rest of the iteration.
**Formalization:** Use the reference driver’s transition on the indexed row. -/
def root4NextRow (row : Fin 9) (j : Nat) (digit : Int) : Fin 9 :=
  nextRow row j digit

/-- **Source:** Russinoff, §10.5, Figure 10.4 and Lemma 10.15.
**Statement:** The reference square-root state takes one selected radix-four digit.
**Proof:** Unfold the reference driver at a successor digit count.
**Formalization:** Project the arithmetic component. -/
theorem root4_step (x : Rat) (j : Nat) :
    root4 x (j+1) =
      rootStep 4 (root4 x j)
        (root4Digit (root4Row x j) j (128 * (root4 x j).remainder).floor) := rfl

/-- **Source:** Russinoff, §10.5, Figure 10.4 and Lemma 10.15.
**Statement:** The saved threshold row follows the same digit selected for the arithmetic.
**Proof:** Unfold the reference driver at a successor digit count.
**Formalization:** Project the threshold-table component. -/
theorem root4_row_succ (x : Rat) (j : Nat) :
    root4Row x (j+1) =
      root4NextRow (root4Row x j) j
        (root4Digit (root4Row x j) j (128 * (root4 x j).remainder).floor) := rfl


/-- **Source:** Russinoff §20.2, Lemma 20.4(b).
**Definition:** An estimated remainder gives strict misses and allows hits one
estimate unit below the actual threshold.
**Rationale:** A shortened subtractor may discard the low bits of its operands.
**Formalization:** Estimates and thresholds count thirty-seconds of the shifted remainder. -/
def Root4EstimateOK (row : Fin 9) (j : Nat) (s : State) (A : Int) : Prop :=
  (∀ i < 4, root4Threshold row j i ≤ A → (root4Threshold row j i : Rat)-1 ≤ 128*s.remainder) ∧
  (∀ i < 4, A < root4Threshold row j i → 128*s.remainder < (root4Threshold row j i : Rat))

/-- **Source:** Russinoff §20.2, Lemmas 20.3 and 20.4.
**Definition:** Reachability for a first exact decision followed by decisions from
a potentially different truncated estimate at each stage.
**Rationale:** The arithmetic proof should accommodate every implementation of
the directed comparison contract.
**Formalization:** Reachability witnesses the saved row and the rational recurrence state. -/
inductive Root4Reachable (x : Rat) : Nat → Fin 9 → State → Prop where
  | initial : Root4Reachable x 0 8 (rootInit x)
  | first : Root4Reachable x 1 (root4Row x 1) (root4 x 1)
  | next {j : Nat} {row : Fin 9} {s : State} (A : Int) (later : 0 < j)
      (previous : Root4Reachable x j row s) (accurate : Root4EstimateOK row j s A) :
      Root4Reachable x (j+1) (root4NextRow row j (root4Digit row j A))
        (rootStep 4 s (root4Digit row j A))

private def Before (x : Rat) (w : Registers) : Nat → Prop
  | 0 => w = ⟨rootInit x, 8⟩
  | 1 => ∃ a : Fin 5, agrees x w (childBox initialBox 0 a)
  | 2 => ∃ a b : Fin 5, agrees x w (childBox (childBox initialBox 0 a) 1 b 1)
  | _+3 => Stable x w

private theorem before (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1)
    {j : Nat} {row : Fin 9} {s : State} (reachable : Root4Reachable x j row s) :
    Before x ⟨s,row⟩ j := by
  induction reachable with
  | initial => rfl
  | first =>
    obtain ⟨a,_,_,ha,_,_⟩ := warmup x xl xh
    exact ⟨a,ha⟩
  | @next j row s A later prev accurate ih =>
    match j with
    | 0 => omega
    | 1 =>
      obtain ⟨a, ha⟩ := ih
      have pos : 0 < (childBox initialBox 0 a).u := by change (0 : Rat) < 1/4; decide +kernel
      obtain ⟨b,hb⟩ := agrees_estimate x ⟨s,row⟩ _ 1 ha pos A 1 accurate.1 accurate.2
      exact ⟨a,b,hb⟩
    | 2 =>
      obtain ⟨a,b,hb⟩ := ih
      have pos : 0 < (childBox (childBox initialBox 0 a) 1 b 1).u := by
        change (0 : Rat) < 1/4/4; decide +kernel
      obtain ⟨c,hc⟩ := agrees_estimate x ⟨s,row⟩ _ 2 hb pos A 1 accurate.1 accurate.2
      exact seed_of_box hc (by change (1/4/4/4 : Rat) = 1/64; decide +kernel)
        (truncated_startup_certificate.2 a b c)
    | n+3 =>
      exact persist_estimate x xl xh n ⟨s,row⟩ ih A accurate.1
        (fun i lt miss => by dsimp only at miss ⊢; exact Rat.le_of_lt (accurate.2 i lt (by omega)))

set_option maxRecDepth 10000 in
private theorem initial_valid :
    (∀ a : Fin 5, let t := childBox initialBox 0 a
      t.low < t.high → Root4RowValid t.row 1 ⟨t.q,t.u,0⟩) ∧
    (∀ a b : Fin 5, let t := childBox (childBox initialBox 0 a) 1 b 1
      t.low < t.high → Root4RowValid t.row 2 ⟨t.q,t.u,0⟩) := by
  simp only [Root4RowValid]
  decide +kernel

/-- **Source:** Russinoff §20.2, Lemma 20.4(c,d).
**Statement:** Every reachable state with valid truncated comparisons satisfies
the quadratic residual bound, normalized root bounds, and the next table-row envelope.
**Proof:** Certify the startup intervals including the error margin on accepted
thresholds. The quadratic invariant and root lattice preserve the saved row thereafter.
**Formalization:** The proof quantifies over every possible sequence of admissible estimates. -/
theorem root4_reachable_invariant (x : Rat) (xl : 1/4 ≤ x) (xh : x < 1)
    {j : Nat} {row : Fin 9} {s : State} (reachable : Root4Reachable x j row s) :
    RootBound (2/3) s ∧ 1/2 ≤ s.value ∧ s.value ≤ 1 ∧ Root4RowValid row j s := by
  have B := before x xl xh reachable
  match j with
  | 0 =>
    change (⟨s,row⟩ : Registers) = ⟨rootInit x, 8⟩ at B
    cases B
    have h := root4_run_bound x xl xh 0
    exact ⟨h.1,h.2.1,h.2.2,by dsimp [Root4RowValid,rootInit]; grind⟩
  | 1 =>
    obtain ⟨a,ha⟩ := B
    obtain ⟨bound,lo,hi⟩ := box_bound ha (startup_certificate.1 a) (by change (0 : Rat) < 1/4; decide +kernel)
    obtain ⟨hrow,hq,hu,_,hl,hh⟩ := ha
    have H := initial_valid.1 a (by grind)
    dsimp only at hrow hq hu
    exact ⟨bound,lo,hi,by simpa only [Root4RowValid,hrow,hq,hu] using H⟩
  | 2 =>
    obtain ⟨a,b,hb⟩ := B
    obtain ⟨bound,lo,hi⟩ := box_bound hb (truncated_startup_certificate.1 a b)
      (by change (0 : Rat) < 1/4/4; decide +kernel)
    obtain ⟨hrow,hq,hu,_,hl,hh⟩ := hb
    have H := initial_valid.2 a b (by grind)
    dsimp only at hrow hq hu
    exact ⟨bound,lo,hi,by simpa only [Root4RowValid,hrow,hq,hu] using H⟩
  | n+3 =>
    exact ⟨B.bound,B.rangelo,B.rangehi,valid_stable B n⟩

/-- **Source:** Russinoff §20.2, Lemma 20.4(e).
**Statement:** The place drops by one radix-four position per digit, the root
lies on that binary grid, and its square plus the scaled residual reconstructs x.
**Proof:** Use the square identity and append one radix-four digit to the prefix.
**Formalization:** Both estimates produce the same recurrence identities regardless
of how the table selected the digit. -/
theorem root4_reachable_decodes {x : Rat} {j : Nat} {row : Fin 9} {s : State}
    (reachable : Root4Reachable x j row s) :
    s.place = (1/4)^j ∧ (∃ k : Int, s.value = (k : Rat)*s.place) ∧
      s.value^2+s.place*s.remainder = x := by
  have advanceExact (n : Nat) (t : State) (digit : Int)
      (place : t.place = (1/4)^n) (grid : ∃ k : Int, t.value = (k : Rat)*t.place)
      (rep : t.value^2+t.place*t.remainder=x) :
      let u := rootStep 4 t digit
      u.place = (1/4)^(n+1) ∧ (∃ k : Int, u.value = (k : Rat)*u.place) ∧
        u.value^2+u.place*u.remainder=x := by
    obtain ⟨k,hk⟩ := grid
    refine ⟨?_, ⟨4*k+digit, ?_⟩, (rootStep_represents 4 (by decide +kernel) t digit).trans rep⟩
    · change t.place/4 = _
      rw [place, Rat.pow_succ]
      grind
    · simp only [rootStep, hk, Rat.intCast_add, Rat.intCast_mul, Rat.intCast_ofNat]
      grind
  have base : (rootInit x).place = (1/4)^0 ∧
      (∃ k : Int, (rootInit x).value = (k : Rat)*(rootInit x).place) ∧
      (rootInit x).value^2+(rootInit x).place*(rootInit x).remainder=x := by
    refine ⟨by change (1 : Rat) = (1/4)^0; decide +kernel, ⟨1, by change (1 : Rat) = 1*1; decide +kernel⟩, ?_⟩
    dsimp [rootInit]
    grind
  induction reachable with
  | initial => exact base
  | first =>
    rw [root4_step x 0]
    exact advanceExact 0 _ _ base.1 base.2.1 base.2.2
  | @next j row s A later prev accurate ih =>
    exact advanceExact j s _ ih.1 ih.2.1 ih.2.2

end FormalArithmetic.SRT
