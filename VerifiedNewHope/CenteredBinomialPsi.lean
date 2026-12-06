import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Centered binomial sampler `ψ_k`

NewHope draws secret and error coefficients from the centered binomial
`ψ_k = HW(a) - HW(b)`, where `a` and `b` are independent uniform `k`-bit
strings (Alkim–Ducas–Pöppelmann–Schwabe, USENIX Security 2016, uses `k = 16`;
the NIST submission uses `k = 8`). Each bit is an integer in `{0, 1}`, so one
sample is an integer in `{-k, …, k}`. Swapping the two bit arrays negates the
sample, which is the exact antipodal symmetry that forces mean zero.
The modulus `q = 12289` strictly dominates both parameter choices, and the
USENIX width `16` still sits inside the open quarter-modulus used by
reconciliation (`4 · 16 < 3q/4`).
-/

open Finset BigOperators

namespace VerifiedNewHope.CenteredBinomialPsi

/-- One centered-binomial sample: sum of per-bit differences `aᵢ - bᵢ`. -/
def psiSample {k : ℕ} (a b : Fin k → ℤ) : ℤ :=
  ∑ i : Fin k, (a i - b i)

/-- The sample is the difference of the two bit-array sums. -/
theorem psiSample_eq_sum_sub {k : ℕ} (a b : Fin k → ℤ) :
    psiSample a b = (∑ i : Fin k, a i) - ∑ i : Fin k, b i := by
  unfold psiSample
  rw [Finset.sum_sub_distrib]

/-- Swapping the two bit arrays negates the sample. -/
theorem psiSample_swap_neg {k : ℕ} (a b : Fin k → ℤ) :
    psiSample b a = - psiSample a b := by
  rw [psiSample_eq_sum_sub, psiSample_eq_sum_sub]
  ring

/-- Identical bit arrays produce the zero sample. -/
theorem psiSample_zero_of_eq {k : ℕ} (a : Fin k → ℤ) :
    psiSample a a = 0 := by
  rw [psiSample_eq_sum_sub]
  ring

/-- A single bit difference of two `{0, 1}`-integers lies in `{-1, 0, 1}`. -/
theorem bitDiff_abs_le {k : ℕ} (a b : Fin k → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1)
    (i : Fin k) : |a i - b i| ≤ 1 := by
  have hlo : -1 ≤ a i - b i := by
    have hai := ha i
    have hbi := hb i
    linarith
  have hhi : a i - b i ≤ 1 := by
    have hai := ha i
    have hbi := hb i
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Summing the constant `1` over `Fin k` recovers the width `k`. -/
theorem sum_one_fin (k : ℕ) :
    (∑ _i : Fin k, (1 : ℤ)) = (k : ℤ) := by
  rw [Finset.sum_const]
  have hcard : (univ : Finset (Fin k)).card = k := by
    rw [Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  simp

/-- Every centered-binomial sample of width `k` satisfies `|ψ_k| ≤ k`. -/
theorem psiSample_abs_le {k : ℕ} (a b : Fin k → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    |psiSample a b| ≤ (k : ℤ) := by
  unfold psiSample
  have hterm : ∀ i ∈ (univ : Finset (Fin k)), |a i - b i| ≤ 1 :=
    fun i _ => bitDiff_abs_le a b ha hb i
  calc
    |∑ i : Fin k, (a i - b i)| ≤ ∑ i : Fin k, |a i - b i| :=
      Finset.abs_sum_le_sum_abs (fun i => a i - b i) univ
    _ ≤ ∑ _i : Fin k, (1 : ℤ) := Finset.sum_le_sum hterm
    _ = (k : ℤ) := sum_one_fin k

/-- Range form of the width bound: `ψ_k(a, b) ∈ {-k, …, k}`. -/
theorem psiSample_range_bounds {k : ℕ} (a b : Fin k → ℤ)
    (ha : ∀ i, 0 ≤ a i ∧ a i ≤ 1) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    -(k : ℤ) ≤ psiSample a b ∧ psiSample a b ≤ (k : ℤ) := by
  exact abs_le.mp (psiSample_abs_le a b ha hb)

/-- USENIX `k = 16` and NIST `k = 8` both fit under `q = 12289`, and four
copies of the USENIX width stay strictly below `3q/4`. -/
theorem newhope_psi16_and_psi8_bounds :
    (16 : ℕ) < 12289 ∧ (8 : ℕ) < 12289 ∧ 4 * 16 < 3 * 12289 / 4 := by
  decide

end VerifiedNewHope.CenteredBinomialPsi
