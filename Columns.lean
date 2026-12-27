import Balanced
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Matrix

/-- Polynomials are columns, in ascending coefficient order. -/
def mat (n : ℕ) (F : ℕ → P) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (F j.val).coeff i.val

def detP (n : ℕ) (F : ℕ → P) : R := (mat n F).det

variable {n i j : ℕ} {F G : ℕ → P}

lemma detP_congr (he : ∀ i < n, F i = G i) : detP n F = detP n G := by
  unfold detP
  congr 1
  ext a b : 1
  simp only [mat,of_apply,he b.val b.isLt]

lemma mat_replace (F : ℕ → P) (hi : i < n) (p : P) :
    mat n (Function.update F i p) =
      (mat n F).updateCol ⟨i,hi⟩ (fun k => p.coeff k.val) := by
  ext k l : 1
  by_cases he : l.val = i
  · have hh : l = ⟨i,hi⟩ := Fin.ext he
    subst l
    simp [mat]
  · have hh : l ≠ ⟨i,hi⟩ := fun h => he (congrArg Fin.val h)
    simp [mat,hh,he]

lemma detP_add (F : ℕ → P) (hi : i < n) (p t : P) :
    detP n (Function.update F i (p+t)) =
      detP n (Function.update F i p) + detP n (Function.update F i t) := by
  simp only [detP,mat_replace _ hi,coeff_add]
  exact det_updateCol_add _ _ _ _

lemma detP_scale (F : ℕ → P) (hi : i < n) (v : R) (p : P) :
    detP n (Function.update F i (C v*p)) =
      v * detP n (Function.update F i p) := by
  simp only [detP,mat_replace _ hi,coeff_C_mul]
  exact det_updateCol_smul _ _ _ _

lemma detP_shift (F : ℕ → P) (hi : i < n) (hj : j < n) (hne : i ≠ j) (v : R) :
    detP n (Function.update F i (F i - C v * F j)) = detP n F := by
  have he : (⟨i,hi⟩ : Fin n) ≠ ⟨j,hj⟩ := fun h => hne (congrArg Fin.val h)
  rw [detP,mat_replace _ hi,detP]
  simpa only [mat,of_apply,coeff_add,coeff_neg,coeff_C_mul,smul_eq_mul,neg_mul,sub_eq_add_neg]
    using det_updateCol_add_smul_self (mat n F) he (-v)


lemma detP_first (hF : ∀ i < n, F (i+1) = X * G i) :
    detP (n+1) F = (F 0).coeff 0 * detP n G := by
  rw [detP, det_succ_row_zero, sum_eq_single (0 : Fin (n+1))]
  · simp only [Fin.val_zero,pow_zero,one_mul]
    have he : (mat (n+1) F).submatrix Fin.succ (Fin.succAbove 0) = mat n G := by
      ext a b : 1
      simp [mat,hF b.val b.isLt]
    rw [he]
    rfl
  · intro j _ hj
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    simp [mat,hF i.val i.isLt]
  · simp

lemma detP_last (F : ℕ → P) (hz : ∀ i < n, (F i).coeff n = 0) :
    detP (n+1) F = (F n).coeff n * detP n F := by
  rw [detP,det_succ_row _ (Fin.last n),sum_eq_single (Fin.last n)]
  · rw [Fin.val_last,pow_add,←mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
    have he : (mat (n+1) F).submatrix (Fin.succAbove (Fin.last n))
        (Fin.succAbove (Fin.last n)) = mat n F := by
      ext a b : 1
      simp [mat]
    rw [he]
    rfl
  · intro j _ hj
    have ht : j.val < n := by
      have h : j.val ≠ n := fun he => hj (Fin.ext he)
      omega
    simp [mat,hz j.val ht]
  · simp

end Sokal
