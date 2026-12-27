import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

noncomputable section
open Finset Polynomial
open scoped BigOperators
namespace Sokal

abbrev R := ℤ[X]
abbrev P := Polynomial R

def q : R := X

lemma q_ne : q ≠ 0 := X_ne_zero
lemma one_sub_q_ne : 1 - q ≠ 0 := by
  intro h
  have he := congrArg (fun p : R => p.coeff 0) h
  simp [q] at he

def L (k : ℕ) : P := 1 + C (q^k) * X

def Q (r s : ℕ) : P :=
  L (s/r) ^ (r-s%r) * L (s/r+1) ^ (s%r)

def child (r s : ℕ) : ℕ := s - s/r

def cut (r s : ℕ) : ℕ := child r (s-1)

@[simp] lemma Q_zero (r : ℕ) : Q r 0 = L 0 ^ r := by simp [Q]

lemma Q_exact (r a : ℕ) : Q r (r*a) = L a ^ r := by
  by_cases hr : r = 0
  · simp [hr]
  simp [Q, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hr)]

lemma Q_repr (r a b : ℕ) (hb : b ≤ r) :
    Q r (r*a+b) = L a ^ (r-b) * L (a+1) ^ b := by
  rcases hb.eq_or_lt with he|hlt
  · subst b
    rw [show r*a+r = r*(a+1) by ring, Q_exact]
    simp
  rw [add_comm]
  have hr : 0 < r := by omega
  simp [Q, Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]


lemma Q_split (r a b : ℕ) (hb : b ≤ r) :
    Q (r+1) ((r+1)*a+b) = L a * Q r (r*a+b) ∧
    Q (r+1) ((r+1)*a+b+1) = L (a+1) * Q r (r*a+b) := by
  rw [Q_repr _ _ _ (show b ≤ r+1 by omega), Q_repr _ _ _ hb,
    add_assoc, Q_repr _ _ _ (show b+1 ≤ r+1 by omega),
    show r+1-b = r-b+1 by omega, Nat.add_sub_add_right]
  constructor <;> simp only [pow_succ] <;> ring

lemma Q_step (r s : ℕ) :
    Q (r+1) s = L (s/(r+1)) * Q r (child (r+1) s) ∧
    Q (r+1) (s+1) = L (s/(r+1)+1) * Q r (child (r+1) s) := by
  have ht : s % (r+1) ≤ r := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hm := Nat.div_add_mod s (r+1)
  have hc : child (r+1) s = r*(s/(r+1))+s%(r+1) := by
    unfold child
    rw [Nat.succ_mul] at hm
    omega
  rw [hc]
  simpa only [hm] using Q_split r (s/(r+1)) (s%(r+1)) ht

lemma Q_cut (r s : ℕ) : Q (r+1) s =
    L (s-cut (r+1) s) * Q r (cut (r+1) s) := by
  cases s with
  | zero => simp [cut,child,pow_succ,mul_comm]
  | succ s =>
    have hh : s+1 - cut (r+1) (s+1) = s/(r+1)+1 := by
      simp only [cut,Nat.add_sub_cancel,child]
      have hx := Nat.div_le_self s (r+1)
      generalize s/(r+1) = v at *
      omega
    rw [hh]
    exact (Q_step r s).2

lemma Q_forward (r s : ℕ) :
    Q (r+1) s - Q (r+1) (s+1) =
      C ((1-q)*q^(s/(r+1))) * (X * Q r (child (r+1) s)) := by
  rw [(Q_step r s).1,(Q_step r s).2]
  simp only [L,pow_succ,map_mul,map_sub,map_one]
  ring

lemma Q_backward (r s : ℕ) :
    Q (r+1) (s+1) - C q * Q (r+1) s =
      C (1-q) * Q r (child (r+1) s) := by
  rw [(Q_step r s).1,(Q_step r s).2]
  simp only [L,pow_succ,map_mul,map_sub,map_one]
  ring


lemma cut_le (r s : ℕ) : cut r s ≤ s := by
  exact le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)

lemma child_mono (r : ℕ) : Monotone (child (r+1)) := by
  apply monotone_nat_of_le_succ
  intro s
  unfold child
  have he : (s + 1)/(r+1) ≤ s/(r+1)+1 := by
    rw [← Nat.add_div_right s (show 0 < r+1 by omega)]
    exact Nat.div_le_div_right (by omega)
  generalize (s+1)/(r+1) = v at *
  generalize s/(r+1) = w at *
  omega

lemma child_bound (r h l s : ℕ) (ha : h ≤ s) (hb : s < l) :
    cut (r+1) h ≤ child (r+1) s ∧ child (r+1) s ≤ cut (r+1) l :=
  ⟨child_mono r (show h-1 ≤ s by omega), child_mono r (show s ≤ l-1 by omega)⟩

lemma child_repr (r a b : ℕ) (hb : b ≤ r) :
    child (r+1) ((r+1)*a+b) = r*a+b := by
  rw [child,add_comm, Nat.add_mul_div_left _ _ (show 0 < r+1 by omega),
    Nat.div_eq_of_lt (by omega),Nat.succ_mul]
  omega

lemma cut_exact (r a : ℕ) : cut (r+1) ((r+1)*a) = r*a := by
  cases a with
  | zero => simp [cut,child]
  | succ a =>
    rw [cut, show (r+1)*(a+1)-1=(r+1)*a+r by rw [Nat.mul_succ];omega,
      child_repr r a r le_rfl,Nat.mul_succ]

@[simp] lemma child_one (s : ℕ) : child 1 s = 0 := by simp [child]

end Sokal
