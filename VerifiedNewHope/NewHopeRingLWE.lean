import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ephemeral Ring-LWE cancellation in NewHope

NewHope (Alkim–Ducas–Pöppelmann–Schwabe) is an ephemeral key exchange in the
ring `R_q = ℤ_q[X] / (Xⁿ + 1)` with official parameters `q = 12289` and
`n = 1024`. Alice sends `b = a · s + e` and Bob sends `b' = a · s' + e'`
together with a reconciled payload built from `v = b · s' + e''`. The shared
ring element before reconciliation is exactly the noise
`e · s' - e' · s + e''`: the public `a` cancels because multiplication is
commutative. The same modulus satisfies `q = 1 (mod 2n)`, so a primitive
`2n`-th root of unity exists in `ℤ/qℤ` and the negacyclic NTT is defined.
Reusing one server ephemeral `(s', e'')` on the shifted client messages
`b` and `b + 1` cancels `e''` and returns `s'` itself.
-/

open Finset BigOperators

namespace VerifiedNewHope.NewHopeRingLWE

/-- Official NewHope modulus. -/
def newhopeQ : ℕ := 12289

/-- Official NewHope ring degree. -/
def newhopeN : ℕ := 1024

/-- Twice the degree: order of the root of unity used by the negacyclic NTT. -/
def newhopeTwoN : ℕ := 2048

/-- Ring-LWE key cancellation. With a shared public `a`, the two parties'
views differ by the noise combination `e · s' - e' · s + e''`. -/
theorem newhope_rlwe_key_diff {R : Type*} [CommRing R]
    (a s e s' e' e'' : R) :
    (a * s + e) * s' + e'' - (a * s' + e') * s =
      e * s' - e' * s + e'' := by
  ring

/-- One coefficient product is bounded by the product of the `ℓ∞` bounds. -/
theorem coeff_prod_abs_le (x y Bf Bg : ℤ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hx : |x| ≤ Bf) (hy : |y| ≤ Bg) :
    0 ≤ Bf * Bg ∧ |x * y| ≤ Bf * Bg := by
  refine ⟨mul_nonneg hBf hBg, ?_⟩
  have hxy : |x * y| = |x| * |y| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.natAbs_mul,
      Nat.cast_mul]
  rw [hxy]
  have h1 : |x| * |y| ≤ Bf * |y| :=
    mul_le_mul_of_nonneg_right hx (abs_nonneg y)
  have h2 : Bf * |y| ≤ Bf * Bg :=
    mul_le_mul_of_nonneg_left hy hBf
  linarith

/-- Summing the constant `c` over `Fin n` multiplies `c` by the length. -/
theorem sum_const_fin (n : ℕ) (c : ℤ) :
    (∑ _i : Fin n, c) = (n : ℤ) * c := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp

/-- The absolute value of an `ℓ∞`-bounded inner product on `Fin n` is at most
`n · Bf · Bg`. -/
theorem newhope_poly_inner_linf_bound {n : ℕ} (f g : Fin n → ℤ) (Bf Bg : ℤ)
    (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ i, |f i| ≤ Bf) (hg : ∀ i, |g i| ≤ Bg) :
    |∑ i : Fin n, f i * g i| ≤ (n : ℤ) * (Bf * Bg) := by
  have hterm : ∀ i ∈ (univ : Finset (Fin n)), |f i * g i| ≤ Bf * Bg :=
    fun i _ => (coeff_prod_abs_le (f i) (g i) Bf Bg hBf hBg (hf i) (hg i)).2
  calc
    |∑ i : Fin n, f i * g i| ≤ ∑ i : Fin n, |f i * g i| :=
      Finset.abs_sum_le_sum_abs (fun i => f i * g i) univ
    _ ≤ ∑ _i : Fin n, Bf * Bg := Finset.sum_le_sum hterm
    _ = (n : ℤ) * (Bf * Bg) := sum_const_fin n (Bf * Bg)

/-- `q - 1` is divisible by `2n = 2048`, and `q = 12n + 1`. -/
theorem newhope_ntt_modulus_12289 :
    (newhopeQ - 1) % newhopeTwoN = 0 ∧
      newhopeTwoN ∣ (newhopeQ - 1) ∧
      newhopeQ = 12 * newhopeN + 1 ∧
      (12289 - 1) % 2048 = 0 ∧
      12289 = 12 * 1024 + 1 := by
  decide

/-- A unit shift of the client message, answered with the same server secret
and the same additive error, returns that secret. -/
theorem newhope_static_secret_reuse_leak_witness (b s' e'' : ℤ) :
    ((b + 1) * s' + e'') - (b * s' + e'') = s' := by
  ring

/-- The shared additive error cancels before the secret is read off. -/
theorem newhope_reused_error_cancels (b s' e'' : ℤ) :
    ((b + 1) * s' + e'') - (b * s' + e'') =
      (b + 1) * s' - b * s' := by
  ring

/-- The degree-1 monomial shift `b ↦ b + 1` isolates `s'` on the nose. -/
theorem newhope_unit_shift_isolates_secret (b s' : ℤ) :
    (b + 1) * s' - b * s' = s' := by
  ring

/-- Both server answers use one ephemeral, so their gap is exactly `s'`. -/
theorem newhope_two_answers_expose_secret (b s' e'' : ℤ) :
    ((b + 1) * s' + e'') - (b * s' + e'') = s' := by
  rw [newhope_reused_error_cancels, newhope_unit_shift_isolates_secret]

end VerifiedNewHope.NewHopeRingLWE
