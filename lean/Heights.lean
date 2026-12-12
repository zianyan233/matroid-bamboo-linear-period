import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import FibStep
open Finset
namespace Bamboo

noncomputable def rounded (s : ℕ) (g : ℝ) : ℕ := ⌈(97:ℝ)/100 * (F s) * g⌉₊

noncomputable def cols (q s : ℕ) (g : ℝ) : ℕ := q * rounded s g + 1

theorem window_size {g : ℝ} (gp : 0 < g) (gu : g < 1) :
    ∃ d : ℕ, 2 ≤ d ∧ d*g < 2 ∧ 2 ≤ ((d:ℝ)+1)*g := by
  let d := ⌈2/g⌉₊ - 1
  have gt : 2 < 2/g := (lt_div_iff₀ gp).mpr (by linarith)
  have h : 2 < ⌈2/g⌉₊ := by
    exact_mod_cast (gt.trans_le (Nat.le_ceil _))
  have hd : (d:ℝ)+1 = ⌈2/g⌉₊ := by
    exact_mod_cast (show d+1 = _ from Nat.sub_add_cancel (show 1 ≤ ⌈2/g⌉₊ by omega))
  refine ⟨d,by unfold d; omega,?_,?_⟩
  · apply (lt_div_iff₀ gp).mp
    have := Nat.ceil_lt_add_one (show 0 ≤ 2/g by linarith)
    linarith
  · rw [hd]
    exact (div_le_iff₀ gp).mp (Nat.le_ceil _)

theorem reach {g : ℝ} (gp : 0 < g) {s k n d : ℕ} (fs : 3 ≤ s)
    (eq : s = k+3+n) (up : 2 ≤ ((d:ℝ)+1)*g) (hr : n=0 ∨ d < F (k+4)) :
    F (n+2) ≤ rounded s g := by
  let t : ℝ := 97/100 * F s * g
  have tpos : 0 < t := mul_pos (mul_pos (by norm_num)
    (show 0 < (F s:ℝ) by exact_mod_cast ((fpos 2).trans_le (fm 3 s fs)))) gp
  rcases hr with rfl | more
  · exact Nat.ceil_pos.mpr tpos
  have dh : (d:ℝ)+1 ≤ F (k+4) := by exact_mod_cast more
  have hh := up.trans (mul_le_mul_of_nonneg_right dh gp.le)
  have f : 0 < (F (k+4):ℝ) := by exact_mod_cast fpos (k+3)
  have e : (50:ℝ) * F (k+4) * ↑(F (n+2)-1 : ℕ) < 97 * F s := by
    rw [eq]; exact_mod_cast envelope k n
  have em := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (F s) : (0:ℝ) ≤ _)
  have me : (↑(F (n+2)-1 : ℕ):ℝ) < t := by
    apply lt_of_mul_lt_mul_left _ f.le
    unfold t
    linarith
  have z := Nat.cast_lt.mp (me.trans_le (Nat.le_ceil t))
  change F (n+2) ≤ ⌈t⌉₊
  omega

theorem width_est (s q : ℕ) {g : ℝ} (gp : 0 < g) :
    (cols q s g : ℝ) ≤ ((97:ℝ)/100 * q * F s) * g + (q+1) := by
  have tp : (0:ℝ) ≤ 97/100 * F s * g :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) gp.le
  have h := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one tp).le
    (Nat.cast_nonneg q : (0:ℝ) ≤ _)
  unfold cols rounded
  rw [Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  linarith

namespace Rank
variable {E : Type} [Fintype E] [DecidableEq E] (M : Rank E)
    {q s : ℕ} {g : E → ℝ}

theorem width_total (h : 1 < q) (large : 100*Fintype.card E ≤ F s)
    (gp : ∀ i, 0 < g i)
    (cap : ∀ A : Finset E, ∑ i ∈ A, g i ≤ M.r A)
    (A : Finset E) (ne : A.Nonempty) :
    ∑ i ∈ A, cols q s (g i) < q * F s * M.r A := by
  let u : ℝ := 97/100 * q * F s
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  have r : (1 : ℝ) ≤ M.r A := by
    have t : (0:ℝ) < M.r A := (sum_pos (fun i _ => gp i) ne).trans_le (cap A)
    exact_mod_cast (show 1 ≤ M.r A from Nat.cast_pos.mp t)
  have z : (∑ i ∈ A, (cols q s (g i):ℝ)) ≤
      u * M.r A + (A.card:ℝ) * (q+1) := by
    calc
      _ ≤ ∑ i ∈ A, (u * g i + (q+1)) :=
        sum_le_sum (fun i _ => width_est s q (gp i))
      _ = u * (∑ i ∈ A, g i) + (A.card:ℝ) * (q+1) := by
        rw [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left (cap A) hu) _
  have x : 100 * (A.card:ℝ) ≤ F s := by
    exact_mod_cast (Nat.mul_le_mul_left 100 (card_le_univ A)).trans large
  have y : (q:ℝ)+1 ≤ 2*q := by
    have : (1:ℝ) < q := by exact_mod_cast h
    linarith
  have qp : 0 < (q:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  have fp : 0 < (F s:ℝ) := by
    have : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
    linarith
  have u1 := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg A.card : (0:ℝ) ≤ _)
  have u2 := mul_le_mul_of_nonneg_left x qp.le
  have u3 := mul_le_mul_of_nonneg_left r (mul_pos qp fp).le
  have v : (A.card:ℝ) * ((q:ℝ)+1) < 3/100 * q * F s * M.r A := by
    linarith [mul_pos qp fp]
  apply (Nat.cast_lt (α:=ℝ)).mp
  rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_mul]
  unfold u at z
  linarith

theorem board (h : 1 < q) (size : 2*Fintype.card E < q) (large : 100*Fintype.card E ≤ F s)
    [NeZero (q*F s)] (gp : ∀ i, 0 < g i)
    (cap : ∀ A : Finset E, ∑ i ∈ A, g i ≤ M.r A) :
    M.realizable (wheel (q*F s)) (fun i => cols q s (g i)) ∧
      ∀ i, cols q s (g i) < q * F s := by
  have all := M.width_total h large gp cap
  have sh (i : E) : cols q s (g i) < q * F s := by
    have a := all {i} (singleton_nonempty _)
    have b := Nat.mul_le_mul_left (q*F s) (M.cap {i})
    rw [sum_singleton] at a
    rw [card_singleton,Nat.mul_one] at b
    exact a.trans_le b
  refine ⟨M.pack _ size (by rw [ZMod.card]; exact dvd_mul_right _ _) ?_ ?_ ?_,sh⟩
  · intro i _
    unfold cols
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
    exact ⟨by decide,by decide⟩
  · rw [ZMod.card]; exact sh
  · rw [ZMod.card]
    intro A
    rcases A.eq_empty_or_nonempty with rfl | ne
    · simp
    exact (all A ne).le

end Rank
end Bamboo

