import Binomial
import Mathlib.GroupTheory.Perm.Fin

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Equiv

/-- Read the first and second halves of the column list alternately. -/
def weave (d : ℕ) : Perm (Fin (d+d)) where
  toFun i := ⟨if i.val%2=0 then i.val/2 else d+i.val/2, by split <;> omega⟩
  invFun j := ⟨if j.val < d then 2*j.val else 2*(j.val-d)+1, by split <;> omega⟩
  left_inv := by
    intro i
    apply Fin.ext
    dsimp
    split_ifs <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp
    split_ifs <;> omega

def countIn (j : ℕ) := if j%2=0 then j/2 else 0

lemma weave_count (d : ℕ) (j : Fin (d+d)) :
    #{i ∈ Iio j | ¬ weave d i < weave d j} = countIn j.val := by
  have h (i : Fin (d+d)) (hl : i < j) :
      (¬ weave d i < weave d j) ↔ (i.val%2 = 1 ∧ j.val%2 = 0) := by
    simp only [Fin.lt_def, weave, coe_fn_mk]
    split_ifs <;> omega
  refine card_eq_of_bijective (fun i hi => ⟨2*i+1, by unfold countIn at hi; split at hi <;> omega⟩)
    ?_ ?_ ?_
  · intro i hi
    obtain ⟨hl,h'⟩ := mem_filter.mp hi
    rw [mem_Iio] at hl
    obtain ⟨ho, he⟩ := (h i hl).mp h'
    refine ⟨i.val/2, by rw [countIn,ite_eq_left he]; omega, ?_⟩
    apply Fin.ext
    dsimp
    omega
  · intro i hi
    unfold countIn at hi
    split at hi
    next he =>
      have hlt : (⟨2*i+1,by omega⟩ : Fin (d+d)) < j := by rw [Fin.lt_def]; dsimp; omega
      exact mem_filter.mpr ⟨mem_Iio.mpr hlt, (h _ hlt).mpr ⟨by dsimp; omega, he⟩⟩
    · omega
  · intro i k hi hk he
    have hh := congrArg Fin.val he
    dsimp at hh
    omega

lemma weave_total (d : ℕ) : (∑ j ∈ range (d+d), countIn j) = d.choose 2 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show d+1+(d+1) = d+d+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      Nat.choose_succ_succ,Nat.choose_one_right,
      show countIn (d+d+1) = 0 by unfold countIn; split <;> omega,
      show countIn (d+d) = d by unfold countIn; split <;> omega]
    rw [add_zero, add_comm]

lemma weave_sign (d : ℕ) : Perm.sign (weave d) = (-1)^(d.choose 2) := by
  rw [Perm.sign_eq_prod_prod_Iio, ← weave_total, ← Fin.sum_univ_eq_sum_range,
    ← prod_pow_eq_pow_sum]
  refine prod_congr rfl (fun j _ => ?_)
  rw [prod_ite,prod_const_one,one_mul,prod_const,weave_count]

end Sokal
