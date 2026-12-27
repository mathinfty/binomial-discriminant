import Bounds

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

lemma unshift {u : R} {e : ℕ} (h : NN (q^e * u)) : NN u := by
  intro i
  have hi := h (i+e)
  rwa [q, coeff_X_pow_mul] at hi

def common (d : ℕ) := (1-q)^(tri d) * q^(2*cone d)

lemma common_ne (d : ℕ) : common d ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ one_sub_q_ne) (pow_ne_zero _ q_ne)

lemma exists_reduced (d : ℕ) : ∃ p : R, NN p ∧ D d = common d * p := by
  cases d with
  | zero =>
    refine ⟨1, nn_one, ?_⟩
    change (E 0 0).det = _
    simp [Matrix.det_fin_zero, common, show cone 0 = 0 by rfl]
  | succ r =>
    obtain ⟨u, hu, e⟩ := D_good r
    have hc : IsCoprime q (1-q) := ⟨1, 1, by ring⟩
    have hd := D_dvd (r+1)
    rw [e] at hd
    obtain ⟨p,rfl⟩ := hc.pow_left.pow_right.dvd_of_dvd_mul_left hd
    exact ⟨p, unshift hu, by rw [e,common,mul_assoc]⟩

def red (d : ℕ) : R := Classical.choose (exists_reduced d)

lemma red_nn (d : ℕ) : NN (red d) := (Classical.choose_spec (exists_reduced d)).1

lemma D_factor (d : ℕ) : D d = common d * red d :=
  (Classical.choose_spec (exists_reduced d)).2

theorem red_step (r : ℕ) (hr : 0 < r) :
    NN (red (r+1) - (1+q^(tri r)) * red r) := by
  have h := recurrence r hr
  rw [D_factor, D_factor] at h
  apply unshift (e := 2 * cone (r+1))
  apply good_cancel (m := tri (r+1))
  convert h using 2
  unfold common
  rw [tri_succ, cone_succ, Nat.mul_add]
  ring

lemma degree_identity (d : ℕ) : tri d + 2 * cone d + cone d = d * tri d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tri_succ, cone_succ]
    linarith only [ih, tri_twice d]

lemma one_q : (1-q) = -(X - C (1 : ℤ)) := by rw [map_one,q]; ring

lemma common_degree (d : ℕ) : (common d).natDegree = tri d + 2 * cone d := by
  unfold common
  rw [natDegree_mul (pow_ne_zero _ one_sub_q_ne) (pow_ne_zero _ q_ne),
    natDegree_pow, one_q, natDegree_neg, natDegree_X_sub_C, mul_one, q, natDegree_X_pow]

lemma common_top (d : ℕ) : (common d).leadingCoeff = (-1)^tri d := by
  rw [common, leadingCoeff_mul, leadingCoeff_pow, one_q, leadingCoeff_neg,
    leadingCoeff_X_sub_C, q, leadingCoeff_pow, leadingCoeff_X, one_pow, mul_one]

theorem red_degree_le (d : ℕ) : (red d).natDegree ≤ cone d := by
  by_cases h : red d = 0
  · simp [h]
  have hu := D_degree d
  rw [D_factor, natDegree_mul (common_ne d) h, common_degree, ← degree_identity] at hu
  exact Nat.le_of_add_le_add_left hu

theorem red_monic_of_pos (d : ℕ) (h : 0 < (red d).coeff (cone d)) :
    (red d).natDegree = cone d ∧ (red d).Monic := by
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (red_degree_le d) h.ne'
  have he : (D d).coeff (d*tri d) = (-1)^tri d * (red d).leadingCoeff := by
    rw [D_factor, ← degree_identity, ← common_degree, ← hd, coeff_mul_degree_add_degree,
      common_top]
  rw [← hd, coeff_natDegree] at h
  have hm := D_end d (by rw [he]; exact mul_ne_zero (by simp) h.ne')
  rw [he] at hm
  refine ⟨hd, ?_⟩
  change (red d).leadingCoeff = 1
  rcases neg_one_pow_eq_or ℤ (tri d) with hs | hs <;> rw [hs] at hm <;>
    simp only [one_mul, neg_mul] at hm <;> omega

end Sokal
