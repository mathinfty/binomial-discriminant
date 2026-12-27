import Branches

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

lemma D_good (r : ℕ) : Good (tri (r+1)) (D (r+1)) := by
  exact ordered_pairs r (fun i => r+1-i+0) (fun i => r+1-(i+1)+0)
    (by intros; omega) (by intros;omega)

lemma branch_correction (r : ℕ) (hr : 0 < r) :
    Good (tri (r+1)) (D (r+1) -
      (1-q)^(r+1) * (q^(tri r) * (q^r * ev r 1 + q^(tri r) * D r))) := by
  let l (i : ℕ) := r*(r-i)
  let h (i : ℕ) := r*(r-i+1)
  let Z i := Classical.choose (edge_decomp r (r-i) hr)
  have hz : InBox r l h Z := fun i _ => (Classical.choose_spec (edge_decomp r (r-i) hr)).1
  have ha : InBox r l h (base r 1) := by
    intro i _
    rw [base, ← Q_exact]
    exact .pure _ (Nat.mul_le_mul_left _ (by omega)) le_rfl
  have hb : InBox r l h (base r 0) := by
    intro i _
    rw [base,Nat.add_zero, ← Q_exact]
    exact .pure _ le_rfl (Nat.mul_le_mul_left _ (by omega))
  have hc : ∀ F, InBox r l h F → Good (tri r) (block (2*r+1) F (fixed r)) := by
    let b := fun i => (r+1)*(r-i)
    have eq : fixed r = row (r+1) b := by
      funext i; exact (Q_exact _ _).symm
    rw [eq]
    intro F hF
    apply odd_mix _ _ _ _ _ _ hF
    intro i hi
    simp only [l,h,b,cut_exact,show r-(i+1)+1=r-i by omega]
    exact ⟨le_rfl,le_rfl⟩
  have ht := two_terms hc ha hb hz
  rw [left_branch,right_branch] at ht
  have he : D (r+1) =
      ((1-q)^(r+1)*q^(tri r)) * block (2*r+1) (base r 1+base r 0+Z) (fixed r) := by
    unfold D ev
    rw [reduce_even r (base (r+1) 0) (fun i => base (r+1) 0 (i+1)) (base r 1+base r 0+Z) (fun i => (1-q)*q^(r-i))
      (L_const _ _) _,prod_mul_distrib,prod_const,card_range,prod_pow_eq_pow_sum,rev_sum']
    · have hh : (fun i => base (r+1) 0 (i+1)) = fixed r := by
        funext i; simp [base,fixed]
      rw [hh]
    intro i hi
    have eq := (Classical.choose_spec (edge_decomp r (r-i) hr)).2
    simp only [Pi.add_apply,base,Nat.add_sub_add_right,show r+1-i=r-i+1 by omega,Nat.add_zero]
    exact eq
  rw [he,tri_succ,mul_assoc,← mul_sub,← mul_sub]
  exact (ht.shift _).more _

end Sokal
