import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedNewHope.HelpRecAgreement

/-- `ℓ₁` norm on `ℤ⁴` in NewHope's doubled coordinates. -/
def l1Norm4 (x0 x1 x2 x3 : ℤ) : ℤ :=
  |x0| + |x1| + |x2| + |x3|

/-- Decoder bit: `true` iff the received `ℓ₁` norm is at least `2q`. -/
def newhopeRec4 (u0 u1 u2 u3 q : ℤ) : Bool :=
  decide (2 * q ≤ l1Norm4 u0 u1 u2 u3)

theorem abs_reverse (x e : ℤ) : |x| - |e| ≤ |x + e| := by
  have h := abs_add_le (x + e) (-e)
  have h' : |x + e + -e| ≤ |x + e| + |-e| := h
  simp only [add_neg_cancel_right, abs_neg] at h'
  linarith

theorem odd_one_le_abs (z : ℤ) : 1 ≤ |2 * z + 1| := by
  by_cases hz : 0 ≤ 2 * z + 1
  · have hge : 1 ≤ 2 * z + 1 := by omega
    simpa [abs_of_nonneg hz] using hge
  · have hlt : 2 * z + 1 < 0 := by omega
    have hge : 1 ≤ -(2 * z + 1) := by omega
    simpa [abs_of_neg hlt] using hge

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

theorem combined_hint_and_noise_below_2q
    (q h0 h1 h2 h3 d0 d1 d2 d3 : ℤ)
    (hH : 2 * l1Norm4 h0 h1 h2 h3 ≤ q)
    (hD : 2 * l1Norm4 d0 d1 d2 d3 < 3 * q) :
    l1Norm4 (h0 + d0) (h1 + d1) (h2 + d2) (h3 + d3) < 2 * q := by
  unfold l1Norm4 at *
  have t0 : |h0 + d0| ≤ |h0| + |d0| := abs_add_le h0 d0
  have t1 : |h1 + d1| ≤ |h1| + |d1| := abs_add_le h1 d1
  have t2 : |h2 + d2| ≤ |h2| + |d2| := abs_add_le h2 d2
  have t3 : |h3 + d3| ≤ |h3| + |d3| := abs_add_le h3 d3
  omega

theorem newhope_rec_decodes_zero
    (q h0 h1 h2 h3 d0 d1 d2 d3 : ℤ)
    (hH : 2 * l1Norm4 h0 h1 h2 h3 ≤ q)
    (hD : 2 * l1Norm4 d0 d1 d2 d3 < 3 * q) :
    newhopeRec4 (h0 + d0) (h1 + d1) (h2 + d2) (h3 + d3) q = false := by
  have hlt := combined_hint_and_noise_below_2q q h0 h1 h2 h3 d0 d1 d2 d3 hH hD
  unfold newhopeRec4
  exact decide_eq_false (by intro hle; linarith [hle, hlt])

theorem newhope_rec_decodes_one
    (q h0 h1 h2 h3 d0 d1 d2 d3 z0 z1 z2 z3 : ℤ)
    (hH : 2 * l1Norm4 h0 h1 h2 h3 ≤ q)
    (hD : 2 * l1Norm4 d0 d1 d2 d3 < 3 * q) :
    4 * q - l1Norm4 (h0 + d0) (h1 + d1) (h2 + d2) (h3 + d3) ≤
        l1Norm4 (2 * q * z0 + q + h0 + d0) (2 * q * z1 + q + h1 + d1)
          (2 * q * z2 + q + h2 + d2) (2 * q * z3 + q + h3 + d3) ∧
    newhopeRec4 (2 * q * z0 + q + h0 + d0) (2 * q * z1 + q + h1 + d1)
      (2 * q * z2 + q + h2 + d2) (2 * q * z3 + q + h3 + d3) q = true := by
  have hdnn : 0 ≤ l1Norm4 d0 d1 d2 d3 := by
    unfold l1Norm4
    linarith [abs_nonneg d0, abs_nonneg d1, abs_nonneg d2, abs_nonneg d3]
  have hq : 0 ≤ q := by
    have hpos : 0 < 3 * q := lt_of_le_of_lt (mul_nonneg (by decide : (0 : ℤ) ≤ 2) hdnn) hD
    omega
  have c0 : q ≤ |2 * q * z0 + q| := odd_coset_coord_lb q z0 hq
  have c1 : q ≤ |2 * q * z1 + q| := odd_coset_coord_lb q z1 hq
  have c2 : q ≤ |2 * q * z2 + q| := odd_coset_coord_lb q z2 hq
  have c3 : q ≤ |2 * q * z3 + q| := odd_coset_coord_lb q z3 hq
  have r0 : |2 * q * z0 + q| - |h0 + d0| ≤ |2 * q * z0 + q + h0 + d0| := by
    simpa [add_assoc] using abs_reverse (2 * q * z0 + q) (h0 + d0)
  have r1 : |2 * q * z1 + q| - |h1 + d1| ≤ |2 * q * z1 + q + h1 + d1| := by
    simpa [add_assoc] using abs_reverse (2 * q * z1 + q) (h1 + d1)
  have r2 : |2 * q * z2 + q| - |h2 + d2| ≤ |2 * q * z2 + q + h2 + d2| := by
    simpa [add_assoc] using abs_reverse (2 * q * z2 + q) (h2 + d2)
  have r3 : |2 * q * z3 + q| - |h3 + d3| ≤ |2 * q * z3 + q + h3 + d3| := by
    simpa [add_assoc] using abs_reverse (2 * q * z3 + q) (h3 + d3)
  unfold l1Norm4 at *
  have hgap :
      4 * q - (|h0 + d0| + |h1 + d1| + |h2 + d2| + |h3 + d3|) ≤
        |2 * q * z0 + q + h0 + d0| + |2 * q * z1 + q + h1 + d1| +
          |2 * q * z2 + q + h2 + d2| + |2 * q * z3 + q + h3 + d3| := by
    linarith
  have herr := combined_hint_and_noise_below_2q q h0 h1 h2 h3 d0 d1 d2 d3 hH hD
  have hle : 2 * q ≤
      |2 * q * z0 + q + h0 + d0| + |2 * q * z1 + q + h1 + d1| +
        |2 * q * z2 + q + h2 + d2| + |2 * q * z3 + q + h3 + d3| := by
    unfold l1Norm4 at herr
    linarith
  refine ⟨hgap, ?_⟩
  unfold newhopeRec4 l1Norm4
  exact decide_eq_true hle

theorem newhope_3q4_vs_1d_q4_gain :
    (3 * (12289 : ℤ)) / 4 = 9216 ∧ (12289 : ℤ) / 4 = 3072 ∧ (9216 : ℤ) = 3 * 3072 := by
  decide

end VerifiedNewHope.HelpRecAgreement
