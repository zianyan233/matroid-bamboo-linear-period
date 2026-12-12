import Restricted

open Finset
namespace Bamboo

variable {E : Type} [DecidableEq E] {g : E → ℝ} {Y : Board ℕ E}

/-- Height on day t+1, after growth and immediately before the cut.
Column 0 is the first day's cut. -/
noncomputable def height (Y : Board ℕ E) (g : E → ℝ) (i : E) : ℕ → ℝ
  | 0 => g i
  | t+1 => if i ∈ Y t then g i else height Y g i t + g i

theorem streak (i : E) (t : ℕ) : ∃ a b : ℕ, a+b=t ∧
    (∀ j < b, i ∉ Y (a+j)) ∧ height Y g i t = ((b:ℝ)+1) * g i := by
  induction t with
  | zero => exact ⟨0,0,rfl,by simp,by simp [height]⟩
  | succ t ih =>
    by_cases c : i ∈ Y t
    · exact ⟨t+1,0,rfl,by simp,by simp [height,c]⟩
    obtain ⟨a,b,h,k,p⟩ := ih
    refine ⟨a,b+1,by omega,?_,?_⟩
    · intro j hj
      by_cases q : j=b
      · rwa [q,h]
      exact k j (by omega)
    · rw [height,if_neg c,p,Nat.cast_succ]; ring

theorem bounded (nn : ∀ i, 0 ≤ g i)
    (times : ∀ i, g i = 0 ∨ ∃ d : ℕ, d*g i < 2 ∧ ∀ t : ℕ, ∃ j < d, i ∈ Y (t+j))
    (i : E) : ∃ C : ℝ, C < 2 ∧ ∀ t, height Y g i t ≤ C := by
  rcases times i with z | ⟨d,l,h⟩
  · refine ⟨0,by norm_num,?_⟩
    intro t
    obtain ⟨_,_,_,_,p⟩ := streak (Y:=Y) (g:=g) i t
    rw [p,z,mul_zero]
  · refine ⟨d*g i,l,?_⟩
    intro t
    obtain ⟨a,b,_,k,p⟩ := streak (Y:=Y) (g:=g) i t
    obtain ⟨j,hj,m⟩ := h a
    have u : b ≤ j := le_of_not_gt (fun lt => k j lt m)
    rw [p]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast u.trans_lt hj) (nn i)

namespace Rank
variable {I : Type} [Fintype I] (M : Rank E)

theorem from_mix (S : I → Finset E) (w : I → ℝ)
    (fi : ∀ j, M.Free (S j)) (p : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1)
    (d : ∀ i, g i = ∑ j, if i ∈ S j then w j else 0)
    (A : Finset E) : ∑ i ∈ A, g i ≤ M.r A := by
  simp_rw [d]
  rw [sum_comm]
  have h (j : I) : (∑ i ∈ A, if i ∈ S j then w j else 0) ≤ w j * M.r A := by
    let U := A.filter (fun i => i ∈ S j)
    have l : U ⊆ S j := by intro i h; exact (mem_filter.mp h).2
    have r : U.card ≤ M.r A :=
      (M.restrict (fi j) l).symm.trans_le (M.mono (filter_subset _ _))
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r) (p j)
  exact (sum_le_sum (fun j _ => h j)).trans (by rw [← sum_mul,one,one_mul])

/-- Every matroid input in the convex-hull convention has a linear
period. The bound is uniform in the day, including the initial delay. -/
theorem garden [Fintype E] (S : I → Finset E) (w : I → ℝ)
    (fi : ∀ j, M.Free (S j)) (p : ∀ j, 0 ≤ w j) (one : ∑ j, w j = 1)
    (d : ∀ i, g i = ∑ j, if i ∈ S j then w j else 0) :
    ∃ T : ℕ, 0 < T ∧ T ≤ 200 * Fintype.card E + 1 ∧ ∃ Y : Board ℕ E,
      M.fits Y ∧ Cycle T Y ∧ ∃ C : ℝ, C < 2 ∧ ∀ t i, height Y g i t ≤ C := by
  have nn (i : E) : 0 ≤ g i := by
    rw [d i]
    exact sum_nonneg (fun j _ => by split; apply p; exact le_rfl)
  obtain ⟨T,t0,t1,Y,ind,cy,times⟩ := M.schedule nn (M.from_mix S w fi p one d)
  refine ⟨T,t0,t1,Y,ind,cy,?_⟩
  choose C small limit using bounded nn times
  rcases isEmpty_or_nonempty E with e | n
  · exact ⟨0,by norm_num,fun _ i => isEmptyElim i⟩
  obtain ⟨i,_,m⟩ := exists_max_image univ C univ_nonempty
  exact ⟨C i,small i,fun t j => (limit j t).trans (m j (mem_univ _))⟩

end Rank
end Bamboo

