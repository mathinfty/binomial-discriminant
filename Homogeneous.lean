import Correction

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Matrix

def bin (n : ℕ) (w : ℕ → ℕ) : P :=
  ∑ i ∈ range (n+1), C ((n.choose i : R) * q^(w i)) * X^i

lemma bin_coeff (n : ℕ) (w : ℕ → ℕ) (i : ℕ) :
    (bin n w).coeff i = (n.choose i : R) * q^(w i) := by
  rw [bin, finsetSum_coeff, sum_eq_single i]
  · simp only [coeff_C_mul_X_pow, ite_true]
  · intro j _ hji
    rw [coeff_C_mul_X_pow, ite_eq_right (Ne.symm hji)]
  · intro h
    have hi : n < i := by simpa [mem_range] using h
    simp [Nat.choose_eq_zero_of_lt hi]

lemma L_bin (r k : ℕ) : L k ^ r = bin r (fun i => k*i) := by
  rw [L, add_comm, add_pow, bin]
  apply sum_congr rfl
  intro i _
  simp only [one_pow, mul_one, mul_pow, pow_mul, map_mul, map_pow, map_natCast]
  ring

lemma L_coeff (r k i : ℕ) :
    (L k ^ r).coeff i = (r.choose i : R) * q^(k*i) := by
  rw [L_bin, bin_coeff]

lemma scale_det {n : ℕ} (A B : Matrix (Fin n) (Fin n) R) (u v : ℕ → ℕ)
    (h : ∀ i j : Fin n, q^(v j) * B i j = q^(u i) * A i j) :
    q^(∑ j ∈ range n, v j) * B.det = q^(∑ i ∈ range n, u i) * A.det := by
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
    ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← det_mul_row, ← det_mul_column]
  congr 1
  ext i j : 1
  exact h i j

def E (r a : ℕ) := mat (2*r) (pair (shift (base r a))
  (shift (fun i => base r a (i+1))))

def wgt (r j : ℕ) := r - (j+1)/2

lemma E_apply (r a : ℕ) (i j : Fin (2*r)) :
    E r a i j = if j.val / 2 ≤ i.val then
      (r.choose (i.val-j.val/2) : R) * q^((wgt r j.val+a)*(i.val-j.val/2))
      else 0 := by
  simp only [E, mat, of_apply, pair, shift, base, wgt]
  split
  · rw [coeff_X_pow_mul', L_coeff, show (j.val+1)/2 = j.val/2 by omega]
  · rw [coeff_X_pow_mul', L_coeff, show (j.val+1)/2 = j.val/2+1 by omega]

lemma idx_sum (r : ℕ) :
    (∑ i ∈ range (2*r), i) = (∑ j ∈ range (2*r), j/2) + r^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show 2*(r+1) = 2*r+1+1 by omega]
    simp only [sum_range_succ, show (2*r+1)/2 = r by omega, show 2*r/2 = r by omega]
    rw [ih]
    ring

lemma ev_one (r : ℕ) : ev r 1 = q^(r^2) * D r := by
  have h := scale_det (E r 0) (E r 1) id (fun j => j/2) (by
    intro i j
    rw [E_apply, E_apply, id_eq, add_zero]
    split
    next hij =>
      rw [mul_left_comm, mul_left_comm (q^i.val), ← pow_add, ← pow_add]
      congr 2
      rw [add_mul, one_mul]
      omega
    · simp)
  simp only [id_eq, idx_sum, pow_add, mul_assoc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ q_ne) h

lemma tri_twice (r : ℕ) : 2 * tri r = r+r^2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [tri_succ, mul_add, ih]
    ring

lemma recurrence (r : ℕ) (hr : 0 < r) :
    Good (tri (r+1)) (D (r+1) -
      (1-q)^(r+1) * (q^(2*tri r) * ((1 + q^(tri r)) * D r))) := by
  have h := branch_correction r hr
  rw [ev_one, ← mul_assoc (q^r), ← pow_add, ← tri_twice, show 2*tri r = tri r + tri r by omega,
    pow_add] at h
  rw [show 2*tri r = tri r + tri r by omega, pow_add]
  convert h using 2
  ring

end Sokal
