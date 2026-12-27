import Homogeneous
import Mathlib.Algebra.Order.Rearrangement

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

open Equiv

lemma offset_sum (d : ℕ) : (∑ i ∈ range (2*d), (i-i/2)) = d^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2*(d+1) = 2*d+1+1 by omega, sum_range_succ, sum_range_succ,
      ih, show 2*d+1-(2*d+1)/2 = d+1 by omega, show 2*d-2*d/2 = d by omega]
    ring

lemma diag_sum (d : ℕ) :
    (∑ j ∈ range (2*d), wgt d j * (j-j/2)) = 2 * cone d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h : ∀ j ∈ range (2*d), wgt (d+1) j * (j-j/2) =
        wgt d j * (j-j/2) + (j-j/2) := by
      intro j hj
      rw [mem_range] at hj
      rw [show wgt (d+1) j = wgt d j + 1 by unfold wgt; omega, add_mul, one_mul]
    rw [show 2*(d+1) = 2*d+1+1 by omega, sum_range_succ, sum_range_succ,
      sum_congr rfl h, sum_add_distrib, ih, offset_sum, cone_succ,
      show wgt (d+1) (2*d) = 1 by unfold wgt; omega,
      show wgt (d+1) (2*d+1) = 0 by unfold wgt; omega,
      show 2*d-2*d/2 = d by omega, mul_add 2 (tri d), tri_twice]
    ring

def inc (i j : ℕ) := i-j/2

def cost {d : ℕ} (σ : Perm (Fin (2*d))) :=
  ∑ j, wgt d j.val * inc (σ j).val j.val

def Legal {d : ℕ} (σ : Perm (Fin (2*d))) :=
  ∀ j : Fin (2*d), j.val/2 ≤ (σ j).val ∧ inc (σ j).val j.val ≤ d

variable {d : ℕ}

lemma cost_lower {σ : Perm (Fin (2*d))} (h : Legal σ) : 2 * cone d ≤ cost σ := by
  have hv : Antivary (fun j : Fin (2*d) => wgt d j.val) (fun j => j.val) := by
    intro i j h
    dsimp only [wgt] at *
    omega
  have step (τ : Perm (Fin (2*d))) (hl : ∀ j : Fin (2*d), j.val/2 ≤ (τ j).val) :
      (∑ j, wgt d j.val * (τ j).val) =
        cost τ + ∑ j : Fin (2*d), wgt d j.val * (j.val/2) := by
    rw [cost, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    rw [← mul_add, inc, Nat.sub_add_cancel (hl j)]
  have H := hv.sum_mul_le_sum_mul_comp_perm (σ := σ)
  have h₀ := step (1 : Perm (Fin (2*d))) (fun j => Nat.div_le_self _ _)
  have hd : cost (1 : Perm (Fin (2*d))) = 2*cone d := by
    unfold cost inc
    exact (Fin.sum_univ_eq_sum_range (fun j => wgt d j * (j-j/2)) (2*d)).trans (diag_sum d)
  simp only [Perm.one_apply, hd] at h₀
  rw [h₀, step σ (fun j => (h j).1)] at H
  exact Nat.le_of_add_le_add_right H

/-- The exponents for the row reweighting. We double both sides in identities. -/
def v (d i : ℕ) := d*i - tri i

lemma twice_v {i : ℕ} (hi : i < 2*d) : 2*v d i + i+i^2 = 2*d*i := by
  have h : i+i^2 ≤ 2*d*i := by
    nlinarith [Nat.mul_le_mul_right i (show i+1 ≤ 2*d by omega)]
  unfold v
  rw [Nat.mul_sub, tri_twice, ← mul_assoc]
  omega

lemma twice_choose (i : ℕ) : 2*i.choose 2 + i = i^2 := by
  cases i with
  | zero => rfl
  | succ i =>
    change 2*tri i + _ = _
    rw [tri_twice]
    ring

def wt (j k : ℕ) := k.choose 2 + (1-j%2)*k

lemma split_weight {i j : ℕ} (hi : i < 2*d) (hj : j < 2*d) (hl : j/2 ≤ i) :
    wgt d j * inc i j + v d (j/2) = v d i + wt j (inc i j) := by
  have hh := twice_choose (inc i j)
  have hv := twice_v hi
  have hu := twice_v (show j/2 < 2*d by omega)
  have h₁ : i = j/2 + inc i j := by unfold inc; omega
  have h₂ : wgt d j + (j/2 + j%2) = d := by unfold wgt; omega
  have h₃ : 1-j%2+j%2=1 := by omega
  unfold wt
  apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega)
  generalize inc i j = k at *
  rw [h₁] at hv ⊢
  linarith only [hv, hu, hh, congrArg (· * (2 * k)) h₂, congrArg (· * (2 * k)) h₃]

end Sokal
