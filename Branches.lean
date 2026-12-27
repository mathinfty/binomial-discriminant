import Extreme

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

def base (r a : ℕ) (i : ℕ) := L (r-i+a)^r

def ev (r a : ℕ) := block (2*r) (base r a) (fun i => base r a (i+1))
def D (r : ℕ) := ev r 0

def fixed (r : ℕ) (i : ℕ) := L (r-i)^(r+1)

lemma degree_base (r a i : ℕ) : (base r a i).natDegree ≤ r := by
  simp [base,natDegree_pow,natDegree_L]

lemma L_const (k r : ℕ) : (L k^r).coeff 0 = 1 := by
  rw [← Q_exact,Q_const]

lemma L_top (k r : ℕ) : (L k^r).coeff r = q^(r*k) := by
  by_cases hr : r = 0
  · simp [hr]
  rw [← Q_exact,top_Q _ _ (by omega)]

lemma left_branch (r : ℕ) :
    block (2*r+1) (base r 1) (fixed r) = q^r * ev r 1 := by
  have he : block (2*r+1) (base r 1) (fixed r) =
      block (2*r+1) (base r 1) (fun i => base r 1 (i+1)) := by
    unfold block
    rw [alt_sub _ r (by omega) le_rfl _ _ (fun i => i+1)
      (fun i => q^(r-i)) (by intros; omega)]
    apply alt_congr (fun _ _ => rfl)
    intro i hi
    change X^i * L (r-i)^(r+1) - C (q^(r-i)) * (X^(i+1) * L (r-(i+1)+1)^r) =
      X^i * L (r-(i+1)+1)^r
    rw [show r-(i+1)+1=r-i by omega,pow_succ,pow_succ X i]
    unfold L
    ring
  rw [he,block_last _ _ r (fun i _ => degree_base _ _ _) (fun i _ => degree_base _ _ _)]
  unfold ev
  simp only [base,Nat.sub_self,zero_add,L_top,mul_one]

  rfl

lemma rev_sum (r : ℕ) : (∑ i ∈ range r, (r-i)) = tri r := by
  induction r with
  | zero => simp
  | succ r ih => rw [sum_range_succ', tri_succ]; simp only [Nat.add_sub_add_right,
      Nat.sub_zero,ih,add_comm]

lemma rev_sum' (r : ℕ) : (∑ i ∈ range (r+1), (r-i)) = tri r := by
  rw [sum_range_succ,rev_sum,Nat.sub_self,add_zero]

lemma right_branch (r : ℕ) :
    block (2*r+1) (base r 0) (fixed r) = q^(tri r) * D r := by
  have he : block (2*r+1) (base r 0) (fixed r) =
      (∏ i ∈ range r, q^(r-i)) * block (2*r+1) (base r 0)
        (fun i => X * base r 0 i) := by
    apply alt_change _ _ (by omega) le_rfl _ _ _ (fun i => i) (fun _ => 1) _ (by intros;omega)
    intro i _
    simp only [shift,fixed,base,Nat.add_zero,map_one,one_mul,pow_succ]
    unfold L
    ring
  rw [he,prod_pow_eq_pow_sum,rev_sum,block_first,base,L_const,one_mul]
  rfl

end Sokal
