import FormalArithmetic.SRT.RootSelection

/-!
# The minimally redundant radix-8 root table

A root digit is in $[-4,4]$. The first iteration uses the fixed row of Figure 10.5.
The next iteration selects one of five rows. From the third iteration onward the
sixty-fourth-grid index of the partial root after *two* iterations determines
the row, with a separate endpoint row for $Q_2=1$. Subsequent changes in the low
digits of the root leave the row unchanged. The finite checks below operate on
integers in units of $1/128$, double the numerators in Figures 10.5–10.7.

## Follow a nonsquare input into the fixed table

Take $x=1/2$, so the initialized partial root is one and the scaled
residual is $-1/2$. In the integer comparator units, the first estimate
is $-512$. The fixed row selects digit $-2$, moving the partial root
to $Q_1=3/4$ at place $1/8$. Its residual is again $-1/2$, so the next
estimate is also $-512$. This time the second-stage row for $3/4$
selects digit $-3$. The equal estimates give different digits because
the square correction depends on the current partial root.

Now $Q_2=45/64$. The stable row is
$64(Q_2-1/2)=13$ and the circuit stores that row for the rest of the
run. `root8Threshold` specifies the three lookup stages from
Russinoff §10.6, Figures 10.5–10.7. See `root8Digit` for the comparator,
`root8Bin` for the saved index, and `root8` for the complete cycle
sequence.
-/

namespace FormalArithmetic.SRT

private def root8First : Array Int := #[0,0,0,0,-64,-176,-272,-352]
private def root8Second : Array (Array Int) :=
  #[#[237,167,97,32,-32,-92,-152,-212], #[292,207,122,42,-42,-122,-192,-267],
    #[352,242,142,47,-47,-142,-232,-322], #[407,282,172,62,-62,-172,-277,-377],
    #[462,327,192,62,-62,-192,-317,-442]]

private def root8Later : Array (Array Int) :=
  #[#[226, 161, 97, 32, -32, -97, -161, -225],
    #[231, 165, 99, 33, -33, -99, -165, -231],
    #[238, 170, 102, 34, -34, -102, -170, -238],
    #[245, 175, 105, 35, -35, -105, -175, -245],
    #[252, 180, 108, 36, -36, -108, -180, -252],
    #[259, 185, 111, 37, -37, -111, -185, -259],
    #[266, 190, 114, 38, -38, -114, -190, -266],
    #[273, 195, 117, 39, -39, -117, -195, -273],
    #[280, 200, 120, 40, -40, -120, -200, -280],
    #[287, 205, 123, 41, -41, -123, -205, -287],
    #[294, 210, 126, 42, -42, -126, -210, -294],
    #[301, 215, 129, 43, -43, -129, -215, -301],
    #[308, 220, 132, 44, -44, -132, -220, -308],
    #[315, 225, 135, 45, -45, -135, -225, -315],
    #[322, 230, 138, 46, -46, -138, -230, -322],
    #[329, 235, 141, 47, -47, -141, -235, -329],
    #[336, 240, 144, 48, -48, -144, -240, -336],
    #[343, 245, 147, 49, -49, -147, -245, -343],
    #[350, 250, 150, 50, -50, -150, -250, -350],
    #[357, 255, 153, 51, -51, -153, -255, -357],
    #[364, 260, 156, 52, -52, -156, -260, -364],
    #[371, 265, 159, 53, -53, -159, -265, -371],
    #[378, 270, 162, 54, -54, -162, -270, -378],
    #[385, 275, 165, 55, -55, -165, -275, -385],
    #[392, 280, 168, 56, -56, -168, -280, -392],
    #[398, 285, 171, 57, -57, -171, -285, -399],
    #[406, 290, 174, 58, -58, -174, -290, -406],
    #[413, 295, 177, 59, -59, -177, -295, -413],
    #[420, 300, 180, 60, -60, -180, -300, -420],
    #[427, 305, 183, 61, -61, -183, -305, -427],
    #[434, 310, 186, 62, -62, -186, -310, -434],
    #[441, 315, 189, 63, -63, -189, -315, -441],
    #[447, 319, 191, 64, -63, -191, -318, -446]]

/-- **Source:** Figures 10.5–10.7.
**Definition:** Read the threshold above the given lower digit for the stage and anchor row.
**Rationale:** Initial and second-iteration tables differ from the stable table.
**Formalization:** Reverse printed column order and scale all entries to integer units of $1/128$. -/
def root8Threshold (stage : Nat) (b : Fin 33) (i : Nat) : Int :=
  let row := match stage with
    | 0 => root8First
    | 1 => root8Second[b.val / 8]?.getD #[]
    | _ + 2 => root8Later[b.val]?.getD #[]
  2 * (row[7-i]?.getD 0)

/-- **Source:** Lemma 10.16.
**Definition:** Select the largest radix-8 square-root digit accepted by the supplied estimate.
**Rationale:** Index zero represents the saturated digit minus four.
**Formalization:** Both scaled thresholds and the scaled remainder estimate are integers. -/
def root8Digit (stage : Nat) (b : Fin 33) (A : Int) : Int :=
  -4 + (selectIndex (root8Threshold stage b) A 8 : Nat)

/-- **Source:** §10.6, the early and stable row index.
**Definition:** Convert the difference of a partial root from one half into a sixty-fourth index.
**Rationale:** The first two emitted digits place the root on that grid.
**Formalization:** Saturate outside valid rows to keep the function total on all rationals. -/
def root8Bin (q : Rat) : Fin 33 :=
  ⟨min ((64 * (q - 1/2)).floor.toNat) 32, by omega⟩

/-- **Source:** §10.6, index definition.
**Definition:** Recover the exact root value at which a selector row was chosen.
**Rationale:** The warm-up roots lie on the grid with denominator sixty-four.
**Formalization:** Add the unsigned row index times the grid step to one half. -/
def root8Anchor (b : Fin 33) : Rat := 1/2 + (b.val : Rat)/64

private theorem bin_anchor (b : Fin 33) : root8Bin (root8Anchor b) = b := by
  have eq : 64 * (root8Anchor b - 1/2) = (((b.val : Nat) : Int) : Rat) := by
    simp only [Rat.intCast_natCast]; dsimp [root8Anchor]; grind
  apply Fin.ext
  dsimp [root8Bin]
  rw [eq, Rat.floor_intCast]
  simp
  omega

private def driverDigit (stage : Nat) (b : Fin 33) (s : State) : Int :=
  root8Digit stage b (128*(8*s.remainder)).floor

/-- **Source:** §10.6, Lemma 10.16.
**Definition:** Iterate using the initial row, the first root's row, then the fixed second root's row.
**Rationale:** Preserving the second row index is necessary for correct lookup at later iterations.
**Formalization:** The exact reference driver floors the shifted remainder on the estimate grid. -/
def root8 (x : Rat) (j : Nat) : State :=
  let s₀ := rootInit x
  let s₁ := rootStep 8 s₀ (driverDigit 0 32 s₀)
  let s₂ := rootStep 8 s₁ (driverDigit 1 (root8Bin s₁.value) s₁)
  match j with
  | 0 => s₀
  | 1 => s₁
  | j + 2 => run (rootStep 8) (fun _ => driverDigit 2 (root8Bin s₂.value)) s₂ j

/-- **Source:** Lemma 10.9, specialized to the radix-8 circuit sequence.
**Statement:** The executable root driver's partial root and residual always decode to the radicand.
**Proof:** Use exact decoding for each warm-up step and induct on the remaining iterations.
**Formalization:** The row selected after two steps is fixed across the induction. -/
theorem root8_represents (x : Rat) (j : Nat) :
    let s := root8 x j
    s.value^2 + s.place*s.remainder = x := by
  let rep (s : State) := s.value^2 + s.place*s.remainder
  have step (s : State) (k : Int) : rep (rootStep 8 s k) = rep s :=
    rootStep_represents _ (by decide +kernel) s k
  have init : rep (rootInit x) = x := by dsimp [rep, rootInit]; grind
  cases j with
  | zero => exact init
  | succ j =>
    cases j with
    | zero => exact (step ..).trans init
    | succ j =>
      let s₁ := root8 x 1
      let s₂ := rootStep 8 s₁ (driverDigit 1 (root8Bin s₁.value) s₁)
      let sel := fun (_ : Nat) => driverDigit 2 (root8Bin s₂.value)
      change rep (run (rootStep 8) sel s₂ j) = x
      induction j with
      | zero => exact (step ..).trans ((step ..).trans init)
      | succ j ih =>
        exact (step ..).trans ih

end FormalArithmetic.SRT
