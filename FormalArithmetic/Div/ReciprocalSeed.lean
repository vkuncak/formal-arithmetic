import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# A table seed for reciprocal refinement

A machine that already has a fused multiply-add can divide by
estimating $1/b$, multiplying by the dividend, and correcting the
result. The first estimate controls how many corrections it will need.
For $1\le b<2$ the lookup table splits the denominator range into 128
equal pieces. Within the piece starting at $1+i/128$ it approximates
the reciprocal by $C_0+C_1x+C_2x^2$, with $x=b-(1+i/128)$ and
$C_1<0$.

The book displays the index's upper three bits as a column and its
lower four bits as a row. This table lists the same triples in increasing
numeric index order. An entry $(u,v,w)$ gives $C_0=u/2^{27}$,
$C_1=-v/2^{17}$, and $C_2=w/2^{12}$.

For $b=1$, the table starts with $u=\mathtt{7FFFFFD}_{16}=2^{27}-3$.
The offset vanishes, and rounding the polynomial once to 24 significant
bits gives a seed of 1.

## From denominator bits to a table address

Start with a significand in $[1,2)$, so its leading bit is known to be 1.
The next seven bits select a table row and the rest locate the argument
inside that row's interval. This lets the approximation use a quadratic
fitted to a short interval. A single polynomial over $[1,2)$ would have
to approximate a much larger change in slope.

For example, $b=5/4+2^{-23}$ selects row 32. Its interval begins at $5/4$,
so only one denominator grid step, $2^{-23}$, enters the polynomial as
the offset. The negative linear coefficient accounts for the reciprocal
decreasing with $b$. The quadratic term captures the change in slope.
At the next interval boundary, the index advances and the offset starts
at zero again.

For Russinoff §11.1, Definition 11.1 and Figures 11.1–11.3, follow
`reciprocalIndex` to the row, `reciprocalCoefficients` to its three stored
numbers, and `reciprocalPolynomial` to the arithmetic. The resulting
`reciprocalSeedExact` still has the full rational value. The nearest-even
rounding step is `rcp24` and its error bound is `rcp24_correct`.
-/

namespace FormalArithmetic.Div

set_option maxRecDepth 4096 in
private def seedTable : Array (Nat × Nat × Nat) := #[
  -- Upper index bits 0.
  (0x7FFFFFD, 0x1FFFB, 0xFCF),
  (0x7F01FC0, 0x1F814, 0xF74),
  (0x7E07E08, 0x1F05A, 0xF18),
  (0x7D11968, 0x1E8CE, 0xEC4),
  (0x7C1F079, 0x1E16C, 0xE6A),
  (0x7B301EA, 0x1DA36, 0xE18),
  (0x7A44C6C, 0x1D32A, 0xDCC),
  (0x795CEB0, 0x1CC44, 0xD7C),
  (0x7878786, 0x1C586, 0xD32),
  (0x77975B9, 0x1BEEE, 0xCEB),
  (0x76B981E, 0x1B87A, 0xCA4),
  (0x75DED92, 0x1B228, 0xC5C),
  (0x7507504, 0x1ABFA, 0xC18),
  (0x7432D64, 0x1A5EE, 0xBD8),
  (0x73615A2, 0x1A002, 0xB98),
  (0x7292CC0, 0x19A36, 0xB5C),
  -- Upper index bits 1.
  (0x71C71C6, 0x19488, 0xB1C),
  (0x70FE3BE, 0x18EF8, 0xAE0),
  (0x70381C0, 0x18986, 0xAA8),
  (0x6F74AE0, 0x18430, 0xA74),
  (0x6EB3E42, 0x17EF6, 0xA40),
  (0x6DF5B0C, 0x179D6, 0xA08),
  (0x6D3A06C, 0x174D2, 0x9DC),
  (0x6C80D90, 0x16FE6, 0x9A8),
  (0x6BCA1AE, 0x16B12, 0x974),
  (0x6B15C08, 0x16658, 0x948),
  (0x6A63BD8, 0x161B4, 0x918),
  (0x69B406A, 0x15D28, 0x8F0),
  (0x6906908, 0x158B2, 0x8C4),
  (0x685B4FC, 0x15450, 0x894),
  (0x67B23A6, 0x15006, 0x870),
  (0x670B450, 0x14BCE, 0x844),
  -- Upper index bits 2.
  (0x6666666, 0x147AC, 0x81C),
  (0x65C393E, 0x1439E, 0x7F8),
  (0x6522C3E, 0x13FA2, 0x7D4),
  (0x6483ED0, 0x13BB8, 0x7A8),
  (0x63E7062, 0x137E2, 0x788),
  (0x634C064, 0x1341E, 0x768),
  (0x62B2E44, 0x1306A, 0x744),
  (0x621B97E, 0x12CC8, 0x724),
  (0x6186186, 0x12936, 0x704),
  (0x60F25DE, 0x125B4, 0x6E4),
  (0x6060606, 0x12242, 0x6C4),
  (0x5FD0180, 0x11EE0, 0x6A8),
  (0x5F417D0, 0x11B8C, 0x688),
  (0x5EB4882, 0x11848, 0x670),
  (0x5E2931E, 0x11510, 0x64C),
  (0x5D9F736, 0x111E8, 0x634),
  -- Upper index bits 3.
  (0x5D1745E, 0x10ECE, 0x618),
  (0x5C90A1E, 0x10BC0, 0x5FC),
  (0x5C0B814, 0x108C0, 0x5E4),
  (0x5B87DDC, 0x105CE, 0x5CC),
  (0x5B05B06, 0x102E8, 0x5B8),
  (0x5A84F32, 0x1000C, 0x598),
  (0x5A05A04, 0x0FD3E, 0x584),
  (0x5987B1A, 0x0FA7C, 0x570),
  (0x590B214, 0x0F7C4, 0x554),
  (0x588FEA0, 0x0F51A, 0x544),
  (0x5816058, 0x0F278, 0x52C),
  (0x579D6EC, 0x0EFE2, 0x518),
  (0x572620A, 0x0ED56, 0x500),
  (0x56B015C, 0x0EAD6, 0x4F0),
  (0x563B48C, 0x0E85E, 0x4D8),
  (0x55C7B4C, 0x0E5F0, 0x4C4),
  -- Upper index bits 4.
  (0x5555556, 0x0E38E, 0x4B8),
  (0x54E4254, 0x0E134, 0x4A4),
  (0x54741FA, 0x0DEE2, 0x48C),
  (0x5405402, 0x0DC9A, 0x47C),
  (0x539782A, 0x0DA5C, 0x46C),
  (0x532AE22, 0x0D826, 0x45C),
  (0x52BF5A8, 0x0D5F8, 0x448),
  (0x5254E7A, 0x0D3D4, 0x43C),
  (0x51EB852, 0x0D1B6, 0x428),
  (0x51832F2, 0x0CFA2, 0x41C),
  (0x511BE18, 0x0CD94, 0x408),
  (0x50B5989, 0x0CB8F, 0x3FA),
  (0x5050506, 0x0C992, 0x3EC),
  (0x4FEC050, 0x0C79C, 0x3E0),
  (0x4F88B2E, 0x0C5AC, 0x3CC),
  (0x4F26566, 0x0C3C4, 0x3C0),
  -- Upper index bits 5.
  (0x4EC4EC4, 0x0C1E4, 0x3B4),
  (0x4E6470A, 0x0C00A, 0x3A4),
  (0x4E04E06, 0x0BE38, 0x39C),
  (0x4DA637C, 0x0BC6A, 0x388),
  (0x4D4873E, 0x0BAA4, 0x37C),
  (0x4CEB917, 0x0B8E5, 0x372),
  (0x4C8F8D2, 0x0B72C, 0x368),
  (0x4C3463E, 0x0B578, 0x358),
  (0x4BDA130, 0x0B3CC, 0x350),
  (0x4B80970, 0x0B224, 0x340),
  (0x4B27ED2, 0x0B082, 0x334),
  (0x4AD012C, 0x0AEE8, 0x330),
  (0x4A79049, 0x0AD50, 0x31E),
  (0x4A22C04, 0x0ABC0, 0x314),
  (0x49CD430, 0x0AA36, 0x310),
  (0x497889E, 0x0A8B0, 0x304),
  -- Upper index bits 6.
  (0x4924924, 0x0A72E, 0x2F4),
  (0x48D159D, 0x0A5B3, 0x2EE),
  (0x487EDE0, 0x0A43C, 0x2E0),
  (0x482D1C0, 0x0A2CA, 0x2D8),
  (0x47DC120, 0x0A15E, 0x2D0),
  (0x478BBCE, 0x09FF6, 0x2C8),
  (0x473C1AA, 0x09E92, 0x2BC),
  (0x46ED290, 0x09D34, 0x2B4),
  (0x469EE58, 0x09BDA, 0x2AC),
  (0x46514DE, 0x09A84, 0x2A4),
  (0x4604602, 0x09932, 0x298),
  (0x45B81A2, 0x097E6, 0x294),
  (0x456C798, 0x0969D, 0x28A),
  (0x45217C4, 0x09558, 0x280),
  (0x44D7204, 0x09418, 0x27C),
  (0x448D639, 0x092DB, 0x272),
  -- Upper index bits 7.
  (0x4444444, 0x091A2, 0x268),
  (0x43FBC04, 0x0906E, 0x264),
  (0x43B3D5A, 0x08F3C, 0x258),
  (0x436C82C, 0x08E10, 0x254),
  (0x4325C54, 0x08CE6, 0x24C),
  (0x42DF9BA, 0x08BC0, 0x244),
  (0x429A044, 0x08A9E, 0x23C),
  (0x4254FCE, 0x08980, 0x23C),
  (0x4210842, 0x08864, 0x230),
  (0x41CC984, 0x0874C, 0x228),
  (0x4189376, 0x08638, 0x224),
  (0x41465FE, 0x08526, 0x21C),
  (0x4104104, 0x08418, 0x214),
  (0x40C2470, 0x0830E, 0x210),
  (0x4081020, 0x08206, 0x20C),
  (0x4040404, 0x08102, 0x208)
]

set_option maxRecDepth 4096 in
private theorem seedTable_size : seedTable.size = 128 := rfl

/-- **Source:** Russinoff, Chapter 11, §11.1, Figs. 11.1–11.3.
**Definition:** Look up the three stored magnitudes for one reciprocal interval.
**Rationale:** A finite index guarantees the selected entry exists.
**Formalization:** Restore the coefficient scales during polynomial evaluation. -/
def reciprocalCoefficients (i : Fin 128) : Nat × Nat × Nat :=
  seedTable[i.val]'(by simpa only [seedTable_size] using i.isLt)

/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1.
**Definition:** Find the table interval for a normalized denominator.
**Rationale:** Multiplying the distance from 1 by 128 makes every interval
one unit wide. Taking its floor selects the interval that contains the input.
**Formalization:** The exact rational floor is retained even on inputs
outside the normalized interval. -/
def reciprocalIndex (b : Rat) : Int := ((128 : Rat) * (b - 1)).floor

/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1.
**Statement:** The table index is in range when the denominator is in `[1,2)`.
**Proof:** The scaled offset is nonnegative and strictly below 128.
Use the order characterization of rational floor for each endpoint.
**Formalization:** The bound justifies a checked array index. -/
theorem reciprocalIndex_bounds (b : Rat) (hlo : 1 ≤ b) (hhi : b < 2) :
    0 ≤ reciprocalIndex b ∧ reciprocalIndex b < 128 := by
  constructor
  · apply Rat.le_floor_iff.mpr
    change (0 : Rat) ≤ 128 * (b - 1)
    exact Rat.mul_nonneg (by decide) ((Rat.le_iff_sub_nonneg 1 b).mp hlo)
  · apply Rat.floor_lt_iff.mpr
    change (128 : Rat) * (b - 1) < 128
    have hx : b - 1 < 1 := Rat.sub_lt_iff.mpr (by
      rw [show (1 : Rat) + 1 = 2 by decide +kernel]
      exact hhi)
    simpa only [Rat.mul_one] using Rat.mul_lt_mul_of_pos_left hx (by decide : 0 < (128 : Rat))

/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1.
**Definition:** Evaluate the quadratic seed for an offset in a table interval.
**Rationale:** The tables store positive magnitudes. Subtract the linear
term and add the constant and quadratic terms.
**Formalization:** Exact rational operations delay rounding until after the sum. -/
def reciprocalPolynomial (i : Fin 128) (offset : Rat) : Rat :=
  let (c0, c1, c2) := reciprocalCoefficients i
  (c0 : Rat) / 2^27 - (c1 : Rat) / 2^17 * offset + (c2 : Rat) / 2^12 * offset^2

/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1.
**Definition:** Evaluate the exact seed polynomial for a denominator in `[1,2)`.
**Rationale:** The table index and displacement select the correct quadratic.
**Formalization:** Off-domain inputs return zero. The normalized branch uses
the range theorem to justify array access. -/
def reciprocalSeedExact (b : Rat) : Rat :=
  if h : 1 ≤ b ∧ b < 2 then
    let i := reciprocalIndex b
    let bounds := reciprocalIndex_bounds b h.1 h.2
    let idx : Fin 128 := ⟨i.toNat, by omega⟩
    reciprocalPolynomial idx (b - (1 + (i : Rat) / 128))
  else 0

set_option maxRecDepth 4096 in
/-- **Source:** Russinoff, Chapter 11, §11.1, Definition 11.1 and Fig. 11.1.
**Statement:** At denominator 1, the exact seed is the constant coefficient
of the first interval, with no linear or quadratic contribution.
**Proof:** The table index and the offset are both zero.
**Formalization:** Kernel reduction evaluates the selected row and the rational.
-/
theorem reciprocalSeedExact_one : reciprocalSeedExact 1 = 134217725 / 134217728 := by
  decide +kernel

end FormalArithmetic.Div
