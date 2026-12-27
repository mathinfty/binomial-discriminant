import Extrema

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Equiv Matrix

variable {d : ℕ} {σ : Perm (Fin (2*d))}

def signed (σ : Perm (Fin (2*d))) : R :=
  ((Perm.sign σ : ℤ) : R) * ∏ j, E d 0 (σ j) j

lemma D_sum (d : ℕ) : D d = ∑ σ : Perm (Fin (2*d)), signed σ :=
  det_apply' (E d 0)

lemma signed_illegal (h : ¬ Legal σ) : signed σ = 0 := by
  unfold Legal at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  unfold signed
  rw [prod_eq_zero (mem_univ j) (by
    rw [E_apply]
    split
    next hi =>
      unfold inc at hj
      rw [Nat.choose_eq_zero_of_lt (hj hi), Nat.cast_zero, zero_mul]
    · rfl), mul_zero]

def fac (σ : Perm (Fin (2*d))) : ℤ :=
  (Perm.sign σ : ℤ) * ∏ j : Fin (2*d), (d.choose (inc (σ j).val j.val) : ℤ)

lemma signed_legal (h : Legal σ) : signed σ = C (fac σ) * q^(cost σ) := by
  unfold signed
  have e : ∀ j : Fin (2*d), E d 0 (σ j) j =
      (d.choose (inc (σ j).val j.val) : R) * q^(wgt d j.val * inc (σ j).val j.val) := by
    intro j
    rw [E_apply, ite_eq_left (h j).1, add_zero]
    rfl
  rw [show C (fac σ) = (fac σ : R) by exact map_intCast C (fac σ)]
  simp only [e, prod_mul_distrib, prod_pow_eq_pow_sum, fac, Int.cast_mul, Int.cast_prod,
    Int.cast_natCast, cost, mul_assoc]

lemma D_dvd (d : ℕ) : q^(2*cone d) ∣ D d := by
  rw [D_sum]
  apply dvd_sum
  intro σ _
  by_cases h : Legal σ
  · rw [signed_legal h]
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (cost_lower h)) _
  · rw [signed_illegal h]
    exact dvd_zero _

lemma D_degree (d : ℕ) : (D d).natDegree ≤ d * tri d := by
  rw [D_sum]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  by_cases h : Legal σ
  · rw [signed_legal h, q]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add, natDegree_X_pow]
    exact cost_upper h
  · simp [signed_illegal h]

lemma D_end (d : ℕ) (ha : (D d).coeff (d * tri d) ≠ 0) :
    (D d).coeff (d * tri d) = 1 ∨ (D d).coeff (d * tri d) = -1 := by
  rw [D_sum, finsetSum_coeff] at ha ⊢
  have ht (τ : Perm (Fin (2*d))) (hn : (signed τ).coeff (d * tri d) ≠ 0) :
      Legal τ ∧ cost τ = d * tri d := by
    have hu : Legal τ := by
      by_contra h
      simp [signed_illegal h] at hn
    refine ⟨hu, ?_⟩
    rw [signed_legal hu, q, coeff_C_mul_X_pow] at hn
    split at hn
    · exact Eq.symm (by assumption)
    · contradiction
  obtain ⟨σ, hσ, hn⟩ := exists_ne_zero_of_sum_ne_zero ha
  obtain ⟨h, he⟩ := ht σ hn
  have hf : fac σ = (Perm.sign σ : ℤ) := by
    rw [fac, prod_eq_one, mul_one]
    intro j _
    rw [extreme_incs h he]
    split <;> simp
  have hz : ∀ τ ∈ univ, τ ≠ σ → (signed τ).coeff (d*tri d) = 0 := by
    intro τ _ hτ
    by_contra hne
    exact hτ (extreme_unique (ht τ hne).1 h (ht τ hne).2 he)
  rw [sum_eq_single_of_mem σ hσ hz, signed_legal h, he, q, coeff_C_mul_X_pow, hf]
  rcases Int.units_eq_one_or (Perm.sign σ) with h₁|h₁ <;> simp [h₁]

end Sokal
