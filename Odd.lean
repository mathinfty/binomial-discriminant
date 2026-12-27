import Corners

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

def row (r : ℕ) (a : ℕ → ℕ) (i : ℕ) := Q r (a i)

/-- Positivity in odd size. -/
theorem odd (r : ℕ) (a b : ℕ → ℕ)
    (h : ∀ i < r, a (i+1) ≤ cut (r+1) (b i) ∧ cut (r+1) (b i) ≤ a i) :
    Good (tri r) (block (2*r+1) (row r a) (row (r+1) b)) := by
  induction r generalizing a b with
  | zero =>
    refine ⟨1,nn_one,?_⟩
    simp [block,alt,detP,Matrix.det_unique,mat,shift,row,Q_const]
  | succ r ih =>
    have ex (i : ℕ) : ∃ z : P, i < r+1 →
        Mix r (cut (r+1) (a (i+1))) (cut (r+1) (a i)) z ∧
        row (r+2) b i - row (r+1) a i -
          C (q^(b i-a (i+1))) * (X * row (r+1) a (i+1)) =
          C (1-q) * (X*z) := by
      by_cases hi : i < r+1
      · obtain ⟨z,he⟩ := local_change r _ _ _ (h i hi).1 (h i hi).2
        exact ⟨z,fun _ => he⟩
      exact ⟨0,fun hx => (hi hx).elim⟩
    let Z i := Classical.choose (ex i)
    have hZ i := Classical.choose_spec (ex i)
    rw [odd_subtract (r+1) _ _ Z (fun i => q^(b i-a (i+1))) (fun i hi => (hZ i hi).2),
      block_reduce (row (r+1) a) Z (r+1) (by omega) (fun i _ => (natDegree_Q (r+1) (a i) (by omega)).le) (by
        intro i hi
        have he : (Z i).natDegree ≤ r := mix_degree (hZ i hi).1
        exact natDegree_mul_le.trans (by rw [natDegree_X];omega)),
      show 2*(r+1)-1=2*r+1 by omega,tri_succ]
    apply Good.more
    unfold row
    rw [Q_const,one_mul,top_Q _ _ (by omega)]
    apply Good.shift
    refine mix_columns Z _ (fun i => cut (r+1) (a (i+1))) (fun i => cut (r+1) (a i))
      ?_ (fun i hi => (hZ i (by omega)).1)
    intro v hv
    apply ih v (fun i => a (i+1))
    · intro i hi
      exact ⟨(hv (i+1) hi).2,(hv i hi.le).1⟩

end Sokal
