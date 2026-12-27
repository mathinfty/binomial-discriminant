import Balanced

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

/-- Sums of admissible columns with weights in the nonnegative monomials. -/
inductive Mix (r l h : ℕ) : P → Prop
  | zero : Mix r l h 0
  | pure (s : ℕ) (hl : l ≤ s) (hh : s ≤ h) : Mix r l h (Q r s)
  | add {p t} : Mix r l h p → Mix r l h t → Mix r l h (p+t)
  | scale (e : ℕ) {p} : Mix r l h p → Mix r l h (C (q^e) * p)

lemma telescope (r h l a b : ℕ) (ha : h ≤ a) (hab : a ≤ b) (hb : b ≤ l) :
    ∃ U V : P, Mix r (cut (r+1) h) (cut (r+1) l) U ∧
      Mix r (cut (r+1) h) (cut (r+1) l) V ∧
      Q (r+1) a - Q (r+1) b = C (1-q) * X * U ∧
      Q (r+1) b - C (q^(b-a)) * Q (r+1) a = C (1-q) * V := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨0,0,.zero,.zero,by simp,by simp⟩
  | succ i hi ih =>
    obtain ⟨U,V,hU,hV,eU,eV⟩ := ih (by omega)
    have ht := child_bound r h l i (by omega) (by omega)
    let W := Q r (child (r+1) i)
    have hW : Mix r (cut (r+1) h) (cut (r+1) l) W := .pure _ ht.1 ht.2
    refine ⟨U + C (q^(i/(r+1))) * W, V * C q + W,
      .add hU (.scale _ hW), ?_, ?_, ?_⟩
    · rw [mul_comm V, ← pow_one q]
      exact .add (.scale _ hV) hW
    · dsimp only [W]
      have he := Q_forward r i
      rw [map_mul] at he
      linear_combination eU + he
    · dsimp only [W]
      rw [show i+1-a = i-a+1 by omega,pow_succ,map_mul]
      linear_combination C q * eV + Q_backward r i


lemma local_change (r h b l : ℕ) (hh : h ≤ cut (r+2) b) (hl : cut (r+2) b ≤ l) :
    ∃ U : P, Mix r (cut (r+1) h) (cut (r+1) l) U ∧
       Q (r+2) b - Q (r+1) l - C (q^(b-h)) * (X * Q (r+1) h) =
         C (1-q) * (X * U) := by
  let c := cut (r+2) b
  have h1 : h ≤ c := hh
  have h2 : c ≤ b := cut_le _ _
  obtain ⟨U,_,hU,_,eU,_⟩ := telescope r h l c l h1 hl le_rfl
  obtain ⟨_,V,_,hV,_,eV⟩ := telescope r h l h c le_rfl h1 hl
  refine ⟨U + C (q^(b-c))*V,.add hU (.scale _ hV),?_⟩
  rw [Q_cut (r+1),show b-h = b-c+(c-h) by omega,pow_add,map_mul]
  change (1+C (q^(b-c))*X)*Q (r+1) c - _ - _ = _
  linear_combination eU + (C (q^(b-c))*X) * eV

lemma Q_const (r s : ℕ) : (Q r s).coeff 0 = 1 := by
  change constantCoeff (Q r s) = 1
  have hz : constantCoeff (X : P) = 0 := by simp
  simp only [Q,L,map_mul,map_pow,map_add,map_one,hz,mul_zero,add_zero,one_pow,mul_one]

lemma natDegree_L (i : ℕ) : (L i).natDegree = 1 := by
  rw [L, natDegree_add_eq_right_of_natDegree_lt, natDegree_C_mul_X _ (pow_ne_zero _ q_ne)]
  rw [natDegree_C_mul_X _ (pow_ne_zero _ q_ne), natDegree_one]
  decide

lemma L_ne (i : ℕ) : L i ≠ 0 := by
  intro he
  simpa [he] using natDegree_L i

lemma natDegree_Q (r s : ℕ) (h : 0 < r) : (Q r s).natDegree = r := by
  have hs := Nat.mod_lt s h
  rw [Q,natDegree_mul (pow_ne_zero _ (L_ne _)) (pow_ne_zero _ (L_ne _))]
  simp only [natDegree_pow,natDegree_L,mul_one]
  omega

lemma top_Q (r s : ℕ) (h : 0 < r) : (Q r s).coeff r = q^s := by
  have hL : ∀ k, (L k).leadingCoeff = q^k := by
    intro k
    rw [← coeff_natDegree,natDegree_L,L]
    rw [coeff_add,coeff_mul_X,coeff_C_zero,coeff_one]
    simp
  have e : (Q r s).coeff r = (Q r s).leadingCoeff := by
    rw [← coeff_natDegree, natDegree_Q r s h]
  rw [e,Q,leadingCoeff_mul,
    leadingCoeff_pow,leadingCoeff_pow,hL,hL,←pow_mul,←pow_mul,←pow_add]
  congr 1
  have hv := Nat.div_add_mod s r
  calc
    _ = s/r*((r-s%r)+s%r)+s%r := by ring
    _ = _ := by rw [Nat.sub_add_cancel (Nat.mod_lt s h).le,mul_comm]; exact hv

end Sokal
