import Weights

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Equiv

lemma double_sum (d : ℕ) (f : ℕ → ℕ) :
    (∑ i ∈ range (2*d), f (i/2)) = (∑ i ∈ range d, f i) + ∑ i ∈ range d, f i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1) = 2*d+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, sum_range_succ, show 2*d/2 = d by omega, show (2*d+1)/2 = d by omega]
    omega

lemma v_sum (d : ℕ) :
    (∑ j ∈ range (2*d), v d (j/2)) = ∑ i ∈ range (2*d), v d i := by
  rw [double_sum, two_mul, sum_range_add]
  congr 1
  conv_lhs => rw [← sum_range_reflect]
  refine sum_congr rfl (fun i hi => ?_)
  rw [mem_range] at hi
  have hv := twice_v (show d-1-i < 2*d by omega)
  have hw := twice_v (show d+i < 2*d by omega)
  have he : d-1-i+(1+i)=d := by omega
  linarith only [hv, hw, congrArg (· * (d-1-i)) he, congrArg (· * (d+i)) he]

variable {d : ℕ} {σ : Perm (Fin (2*d))}

lemma inc_sum (h : Legal σ) : (∑ j : Fin (2*d), inc (σ j).val j.val) = d^2 := by
  have e : (∑ j, (σ j).val) = ∑ j : Fin (2*d), (j.val/2 + inc (σ j).val j.val) := by
    refine sum_congr rfl (fun j _ => ?_)
    exact (Nat.add_sub_of_le (h j).1).symm
  rw [Equiv.sum_comp σ Fin.val, sum_add_distrib,
    Fin.sum_univ_eq_sum_range (fun i => i), Fin.sum_univ_eq_sum_range (fun i => i/2),
    idx_sum] at e
  exact (Nat.add_left_cancel e).symm

lemma cost_eq (h : Legal σ) :
    cost σ = ∑ j : Fin (2*d), wt j.val (inc (σ j).val j.val) := by
  have he := sum_congr (s₁ := univ) rfl (fun (j : Fin (2*d)) _ =>
    split_weight (σ j).isLt j.isLt (h j).1)
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp σ (fun i => v d i.val),
    Fin.sum_univ_eq_sum_range (fun i => v d (i/2)), Fin.sum_univ_eq_sum_range (v d),
    v_sum, add_comm (∑ _ ∈ range _, v _ _)] at he
  exact Nat.add_right_cancel he

lemma wt_le {k : ℕ} (j : ℕ) (hk : k ≤ d) : 2*wt j k ≤ (d+1)*k := by
  have h := twice_choose k
  unfold wt
  rcases Nat.mod_two_eq_zero_or_one j with hj|hj <;> rw [hj] <;>
    norm_num <;> nlinarith

lemma wt_extreme {k j : ℕ} (hk : k ≤ d) (h : 2*wt j k = (d+1)*k) :
    k = 0 ∨ j%2 = 0 ∧ k = d := by
  by_cases h₀ : k = 0
  · exact Or.inl h₀
  right
  have hk' : 0 < k := by omega
  have hc := twice_choose k
  unfold wt at h
  rcases Nat.mod_two_eq_zero_or_one j with hj|hj
  · refine ⟨hj, ?_⟩
    rw [hj] at h
    norm_num at h
    apply Nat.eq_of_mul_eq_mul_right hk'
    linarith
  · rw [hj] at h
    norm_num at h
    linarith [Nat.mul_le_mul_right k hk]

lemma cost_upper (h : Legal σ) : cost σ ≤ d * tri d := by
  have h₁ := sum_le_sum (s := univ) (fun (j : Fin (2*d)) _ => wt_le j.val (h j).2)
  rw [← mul_sum, ← mul_sum, ← cost_eq h, inc_sum h] at h₁
  linarith only [h₁, congrArg (d * ·) (tri_twice d)]


lemma extreme_incs (h : Legal σ) (he : cost σ = d * tri d) (j : Fin (2*d)) :
    inc (σ j).val j.val = if j.val%2 = 0 then d else 0 := by
  have hw : ∀ j : Fin (2*d), inc (σ j).val j.val = 0 ∨
      j.val%2 = 0 ∧ inc (σ j).val j.val = d := by
    have eq := sum_eq_sum_iff_of_le (s := univ)
      (fun (i : Fin (2*d)) _ => wt_le i.val (h i).2)
    have a := eq.mp (by
      rw [← mul_sum, ← mul_sum, ← cost_eq h, inc_sum h, he]
      linarith only [congrArg (d * ·) (tri_twice d)])
    exact fun i => wt_extreme (h i).2 (a i (mem_univ _))
  have hj := (h j).1
  have e := hw j
  split
  next h₀ =>
    let i : Fin (2*d) := ⟨j.val+1, by omega⟩
    have hi : i.val = j.val+1 := rfl
    have h₁ := hw i
    have h₂ := (h i).1
    have h₃ : σ i ≠ σ j := σ.injective.ne (by omega)
    unfold inc at *
    omega
  · omega

lemma extreme_unique {τ : Perm (Fin (2*d))} (h : Legal σ) (h' : Legal τ)
    (he : cost σ = d * tri d) (he' : cost τ = d * tri d) : σ = τ := by
  ext j
  have hh := (extreme_incs h he j).trans (extreme_incs h' he' j).symm
  have h₁ := (h j).1
  have h₂ := (h' j).1
  unfold inc at hh
  omega

end Sokal
