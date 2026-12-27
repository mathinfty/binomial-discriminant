import Weights
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

/-- Sokal's binomial polynomial in x over ℤ[q]. -/
def F (n : ℕ) := bin n (fun i => i.choose 2)
def G (d : ℕ) := bin d (fun i => i.choose 2 + i)

lemma F_coeff (n k : ℕ) : (F n).coeff k = (n.choose k : R)*q^(k.choose 2) :=
  bin_coeff _ _ _

lemma G_coeff (n k : ℕ) : (G n).coeff k = (n.choose k : R)*q^(k.choose 2+k) :=
  bin_coeff _ _ _

lemma bin_degree (n : ℕ) (w : ℕ → ℕ) : (bin n w).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_) ?_
  · intro i h
    rw [bin_coeff,Nat.choose_eq_zero_of_lt h,Nat.cast_zero,zero_mul]
  · rw [bin_coeff,Nat.choose_self,Nat.cast_one,one_mul]
    exact pow_ne_zero _ q_ne

lemma F_degree (n : ℕ) : (F n).natDegree = n := bin_degree _ _
lemma G_degree (n : ℕ) : (G n).natDegree = n := bin_degree _ _

lemma tc (n : ℕ) : n.choose 2 + n = tri n := by
  rw [tri, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

lemma F_lead (d : ℕ) : (F (d+1)).leadingCoeff = q^(tri d) := by
  rw [← coeff_natDegree, F_degree, F_coeff, Nat.choose_self, Nat.cast_one, one_mul]
  rfl

lemma G_top (d : ℕ) : (G d).coeff d = q^(tri d) := by
  rw [G_coeff, Nat.choose_self, Nat.cast_one, one_mul, tc]

lemma F_succ (d : ℕ) : F (d+1) = F d + G d * X := by
  ext i : 2
  rw [coeff_add]
  cases i with
  | zero => simp [F_coeff]
  | succ i =>
    rw [coeff_mul_X, F_coeff, F_coeff, G_coeff, Nat.choose_succ_succ d i,
      Nat.cast_add, tc]
    change _ * q^(tri i) = _ * q^(tri i) + _
    ring

lemma F_derivative (d : ℕ) : derivative (F (d+1)) = C ((d+1 : ℕ) : R) * G d := by
  ext i : 2
  have h := congrArg (fun a : ℕ => (a : R)) (Nat.add_one_mul_choose_eq d i)
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [coeff_derivative, F_coeff, coeff_C_mul, G_coeff, tc, Nat.cast_add, Nat.cast_one]
  change _ * q^(tri i) * _ = _
  rw [← mul_assoc, h]
  ring

lemma discr_resultant (d : ℕ) :
    (F (d+1)).discr = ((d+1 : ℕ) : R)^(d+1) *
      ((-1)^(d.choose 2) * (F d).resultant (G d) d d) := by
  have hd : 0 < (F (d+1)).degree := natDegree_pos_iff_degree_pos.mp (by rw [F_degree]; omega)
  have h := resultant_deriv hd
  rw [F_degree, Nat.add_sub_cancel, F_lead, F_derivative, resultant_C_mul_right] at h
  have he : (d+1)*d/2 = tri d := by rw [tri,Nat.choose_two_right,Nat.add_sub_cancel]
  rw [he, F_succ d, resultant_add_mul_left _ _ _ _ _ (by rw [natDegree_X]; omega)
    (G_degree d).le, resultant_succ_left_deg _ _ _ _ (F_degree d).le,
    G_top, ← F_succ] at h
  apply mul_left_cancel₀ (show (-1:R)^tri d * q^tri d ≠ 0 from
    mul_ne_zero (pow_ne_zero _ (by simp)) (pow_ne_zero _ q_ne))
  rw [← h]
  have hsign : (-1 : R)^tri d * (-1 : R)^d.choose 2 = (-1 : R)^d := by
    rw [← tc, pow_add]
    rcases neg_one_pow_eq_or R (d.choose 2) with h₀|h₀ <;> rw [h₀] <;> ring
  linear_combination -((d+1 : ℕ) : R)^(d+1) * q^tri d *
    ((F d).resultant (G d) d d) * hsign

end Sokal
