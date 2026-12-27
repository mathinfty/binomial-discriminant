import Shuffle
import Extrema

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Equiv Matrix

/-- Interlaced Sylvester matrix before the diagonal change. -/
def syl (d : ℕ) : Matrix (Fin (2*d)) (Fin (2*d)) R :=
  ((sylvester (F d) (G d) d d).submatrix id (weave d)).submatrix
    (finCongr (two_mul d)) (finCongr (two_mul d))

lemma syl_det (d : ℕ) :
    (syl d).det = (-1)^(d.choose 2) * (F d).resultant (G d) d d := by
  rw [syl, det_submatrix_equiv_self, det_permute', weave_sign, resultant]
  simp

lemma syl_apply (d : ℕ) (i j : Fin (2*d)) :
    syl d i j = if j.val/2 ≤ i.val ∧ inc i.val j.val ≤ d then
      (d.choose (inc i.val j.val) : R) * q^(wt j.val (inc i.val j.val)) else 0 := by
  let k : Fin d := ⟨j.val/2,by omega⟩
  have hi : (finCongr (two_mul d) i).val = i.val := rfl
  have hk : k.val = j.val/2 := rfl
  have hh : (finCongr (two_mul d) i).val ∈ Set.Icc k.val (k.val+d) ↔
      j.val/2 ≤ i.val ∧ inc i.val j.val ≤ d := by
    rw [Set.mem_Icc, hi, hk, inc]
    omega
  unfold syl
  rw [submatrix_apply, submatrix_apply, id_eq, sylvester, of_apply]
  rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj
  · have h : weave d (finCongr (two_mul d) j) = Fin.castAdd d k := by
      apply Fin.ext
      change (if j.val%2=0 then j.val/2 else d+j.val/2) = k.val
      rw [ite_eq_left hj, hk]
    rw [h, Fin.addCases_left, G_coeff]
    simp only [hh]
    simp [hk,wt,hj,inc]
  · have h : weave d (finCongr (two_mul d) j) = Fin.natAdd d k := by
      apply Fin.ext
      change (if j.val%2=0 then j.val/2 else d+j.val/2) = d+k.val
      rw [ite_eq_right (by omega), hk]
    rw [h, Fin.addCases_right, F_coeff]
    simp only [hh]
    simp [hk,wt,hj,inc]

lemma rescale (d : ℕ) (i j : Fin (2*d)) :
    q^(v d (j.val/2)) * E d 0 i j = q^(v d i.val) * syl d i j := by
  rw [syl_apply, E_apply, add_zero]
  by_cases h : j.val/2 ≤ i.val
  · rw [ite_eq_left h]
    by_cases hk : inc i.val j.val ≤ d
    · rw [ite_eq_left ⟨h,hk⟩, mul_left_comm, mul_left_comm (q^(v d i.val)),
        ← pow_add, ← pow_add, add_comm (v d (j.val/2))]
      exact congrArg (fun a => (d.choose (inc i.val j.val) : R) * q^a)
        (split_weight i.isLt j.isLt h)
    · rw [ite_eq_right (by omega)]
      unfold inc at hk
      rw [Nat.choose_eq_zero_of_lt (by omega : d < i.val-j.val/2)]
      simp
  · simp [h]

lemma D_syl (d : ℕ) : D d = (syl d).det := by
  have h := scale_det (syl d) (E d 0) (v d) (fun j => v d (j/2)) (rescale d)
  rw [v_sum] at h
  exact mul_left_cancel₀ (pow_ne_zero _ q_ne) h

theorem discr_eq_D (d : ℕ) :
    (F (d+1)).discr = ((d+1 : ℕ) : R)^(d+1) * D d := by
  rw [discr_resultant, D_syl, syl_det]

end Sokal
