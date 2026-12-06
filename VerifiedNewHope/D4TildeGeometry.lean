import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scaled integer geometry of the `D̃₄` Voronoi cell

NewHope (Alkim–Ducas–Pöppelmann–Schwabe, USENIX Security 2016, §4) encodes one
reconciliation bit by a coset of `D̃₄ = ℤ⁴ ∪ ((1/2,1/2,1/2,1/2) + ℤ⁴)`. Clearing
the factor `1/2` puts bit `0` on `2q · ℤ⁴` and bit `1` on `(q,q,q,q) + 2q · ℤ⁴`.
Each coset coordinate is `q · (2zᵢ + 1)` with `|2zᵢ + 1| ≥ 1`, so the `ℓ₁` gap
is at least `4q`, and open balls of radius `2q` about the two cosets are disjoint.
-/

namespace VerifiedNewHope.D4TildeGeometry

/-- `ℓ₁` norm on `ℤ⁴`, the scaled integer model of the `D̃₄` cell. -/
def l1Norm4 (x0 x1 x2 x3 : ℤ) : ℤ :=
  |x0| + |x1| + |x2| + |x3|

theorem l1Norm4_nonneg (x0 x1 x2 x3 : ℤ) : 0 ≤ l1Norm4 x0 x1 x2 x3 := by
  unfold l1Norm4
  have h0 : 0 ≤ |x0| := abs_nonneg x0
  have h1 : 0 ≤ |x1| := abs_nonneg x1
  have h2 : 0 ≤ |x2| := abs_nonneg x2
  have h3 : 0 ≤ |x3| := abs_nonneg x3
  linarith

theorem l1Norm4_neg (x0 x1 x2 x3 : ℤ) :
    l1Norm4 (-x0) (-x1) (-x2) (-x3) = l1Norm4 x0 x1 x2 x3 := by
  unfold l1Norm4
  simp [abs_neg]

theorem l1Norm4_triangle (x0 y0 x1 y1 x2 y2 x3 y3 : ℤ) :
    l1Norm4 (x0 + y0) (x1 + y1) (x2 + y2) (x3 + y3) ≤
      l1Norm4 x0 x1 x2 x3 + l1Norm4 y0 y1 y2 y3 := by
  unfold l1Norm4
  have h0 : |x0 + y0| ≤ |x0| + |y0| := abs_add_le x0 y0
  have h1 : |x1 + y1| ≤ |x1| + |y1| := abs_add_le x1 y1
  have h2 : |x2 + y2| ≤ |x2| + |y2| := abs_add_le x2 y2
  have h3 : |x3 + y3| ≤ |x3| + |y3| := abs_add_le x3 y3
  linarith

/-- Distance from the origin to the half-lattice center `(q, q, q, q)`. -/
theorem d4_half_shift_separation (q : ℤ) (hq : 0 ≤ q) :
    l1Norm4 q q q q = 4 * q := by
  unfold l1Norm4
  simp only [abs_of_nonneg hq]
  ring

/-- An odd multiple of a nonnegative integer is at least that integer. -/
theorem odd_one_le_abs (z : ℤ) : 1 ≤ |2 * z + 1| := by
  by_cases hz : 0 ≤ 2 * z + 1
  · have hpos : 0 < 2 * z + 1 := by omega
    have hge : 1 ≤ 2 * z + 1 := by omega
    simpa [abs_of_nonneg hz] using hge
  · have hlt : 2 * z + 1 < 0 := by omega
    have hge : 1 ≤ -(2 * z + 1) := by omega
    simpa [abs_of_neg hlt] using hge

/-- Each doubled coset coordinate satisfies `q ≤ |2 q z + q|`. -/
theorem odd_coset_coord_lb (q z : ℤ) (hq : 0 ≤ q) : q ≤ |2 * q * z + q| := by
  have hfac : 2 * q * z + q = q * (2 * z + 1) := by ring
  rw [hfac]
  have hodd : 1 ≤ |2 * z + 1| := odd_one_le_abs z
  by_cases hm : 0 ≤ 2 * z + 1
  · have hone : 1 ≤ 2 * z + 1 := by simpa [abs_of_nonneg hm] using hodd
    have hprod : 0 ≤ q * (2 * z + 1) := mul_nonneg hq hm
    rw [abs_of_nonneg hprod]
    have hmul : q * 1 ≤ q * (2 * z + 1) := mul_le_mul_of_nonneg_left hone hq
    linarith
  · have hlt : 2 * z + 1 < 0 := by omega
    have hone : 1 ≤ -(2 * z + 1) := by simpa [abs_of_neg hlt] using hodd
    have hprod : q * (2 * z + 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hq (le_of_lt hlt)
    rw [abs_of_nonpos hprod]
    have hmul : q * 1 ≤ q * -(2 * z + 1) := mul_le_mul_of_nonneg_left hone hq
    have hr : q * -(2 * z + 1) = -(q * (2 * z + 1)) := by ring
    linarith

/-- Minimum `ℓ₁` distance from `0` to the bit-`1` coset `(q,q,q,q) + 2q·ℤ⁴`. -/
theorem d4_coset_min_l1_distance (q z0 z1 z2 z3 : ℤ) (hq : 0 ≤ q) :
    4 * q ≤
      l1Norm4 (2 * q * z0 + q) (2 * q * z1 + q) (2 * q * z2 + q) (2 * q * z3 + q) := by
  unfold l1Norm4
  have h0 := odd_coset_coord_lb q z0 hq
  have h1 := odd_coset_coord_lb q z1 hq
  have h2 := odd_coset_coord_lb q z2 hq
  have h3 := odd_coset_coord_lb q z3 hq
  linarith

/--
Open `ℓ₁` balls of radius `2q` about a bit-`0` point and a bit-`1` point are
disjoint: equality would force a coset vector of norm `≥ 4q` into a ball of
radius strictly less than `4q`.
-/
theorem d4_voronoi_disjoint_balls
    (q z0 z1 z2 z3 e0 e1 e2 e3 e0' e1' e2' e3' : ℤ)
    (hq : 0 ≤ q)
    (he : l1Norm4 e0 e1 e2 e3 < 2 * q)
    (he' : l1Norm4 e0' e1' e2' e3' < 2 * q)
    (h0 : e0 = 2 * q * z0 + q + e0')
    (h1 : e1 = 2 * q * z1 + q + e1')
    (h2 : e2 = 2 * q * z2 + q + e2')
    (h3 : e3 = 2 * q * z3 + q + e3') : False := by
  have hd0 : e0 + (-e0') = 2 * q * z0 + q := by omega
  have hd1 : e1 + (-e1') = 2 * q * z1 + q := by omega
  have hd2 : e2 + (-e2') = 2 * q * z2 + q := by omega
  have hd3 : e3 + (-e3') = 2 * q * z3 + q := by omega
  have htri :=
    l1Norm4_triangle e0 (-e0') e1 (-e1') e2 (-e2') e3 (-e3')
  rw [l1Norm4_neg e0' e1' e2' e3', hd0, hd1, hd2, hd3] at htri
  have hmin := d4_coset_min_l1_distance q z0 z1 z2 z3 hq
  have hsum : l1Norm4 e0 e1 e2 e3 + l1Norm4 e0' e1' e2' e3' < 4 * q := by
    have htwice : (2 : ℤ) * q + 2 * q = 4 * q := by ring
    linarith
  linarith

end VerifiedNewHope.D4TildeGeometry
