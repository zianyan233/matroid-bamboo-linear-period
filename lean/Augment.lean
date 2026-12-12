import Connect

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype J] [Nonempty J]
    {P : Clock J} {w : E → ℕ} {X Y : Board J E} {i a e : E} {H W : Finset E}

/-- No positive-width set of finished, non-root arcs winds an integer number
of turns. This condition, not distinct widths, is what is needed. -/
def Untied (H : Finset E) (e : E) (w : E → ℕ) (D : ℕ) :=
  ∀ A ⊆ H, e ∉ A → A.Nonempty → ¬ D ∣ ∑ i ∈ A, w i

theorem Untied.minimal {D : ℕ} (h : Untied H e w D) (sub : W ⊆ H)
    (wind : D ∣ ∑ i ∈ W, w i) {A : Finset E} (u : A ⊆ W)
    (root : e ∈ A) (z : D ∣ ∑ i ∈ A, w i) : A = W := by
  by_contra bad
  have n : (W \ A).Nonempty := sdiff_nonempty.mpr (fun g => bad (Subset.antisymm u g))
  apply h _ (sdiff_subset.trans sub) (fun g => (mem_sdiff.mp g).2 root) n
  rw [← sum_sdiff u] at wind
  exact (Nat.dvd_add_iff_left z).mpr wind

namespace Rank
variable (M : Rank E) [DecidableEq J]

theorem forced (h : M.Failure P w e) (a : e ∈ W)
    (s : Sheet P w X) (f : M.fits X) (dest : M.fits (shift P W X))
    (sub : W ⊆ H) (u : Untied H e w (Fintype.card J))
    (wind : Fintype.card J ∣ ∑ i ∈ W, w i)
    (iW : i ∈ W) (step : M.admissible P X i) : False := by
  have g : e ≠ i := by
    rintro rfl
    obtain ⟨j,⟨x,y⟩,v⟩ := step
    exact h (M.add_one s f y (Or.inl x) v)
  obtain ⟨q⟩ := M.trace h (mem_erase.mpr ⟨g,a⟩)
    (s.turn i) (M.delay s f step)
  have last : M.fits (shift P q.W (q.run q.L)) := by
    rw [q.finish,shift_erase _ _ iW]; exact dest
  obtain ⟨k,_,b⟩ := M.stalled_count (q.bands _ le_rfl) (q.ok _ le_rfl) last q.stuck
  have eq := u.minimal sub wind (q.sub.trans (erase_subset _ _)) q.root ⟨k,b⟩
  exact (mem_erase.mp (q.sub (eq.symm ▸ iW))).1 rfl

theorem augment (s : Sheet P w X) (f : M.fits X)
    (short : ∀ i, w i < Fintype.card J) (a : e ∈ H)
    (all : ∀ j, X j ⊆ H) (u : Untied H e w (Fintype.card J))
    (strict : ∀ A ⊆ H, e ∈ A → ∑ i ∈ A, w i < Fintype.card J * M.r A) :
    ∃ Y, Sheet P (plus w e) Y ∧ M.fits Y := by
  by_contra deny
  have h : M.Failure P w e := deny
  obtain ⟨q⟩ := M.trace h a s f
  have last : M.fits (shift P q.W (q.run q.L)) := by
    rw [q.finish]; intro j; rw [shift_all P all j]; exact f _
  obtain ⟨k,b,d⟩ := M.stalled_count (q.bands _ le_rfl) (q.ok _ le_rfl) last q.stuck
  have slack : k < M.r q.W := by
    have t := strict _ q.sub q.root
    rw [d] at t
    exact Nat.lt_of_mul_lt_mul_left t
  have v := q.movie s short all
  by_cases z : w e = 0
  · have w0 : q.W = {e} := (u.minimal q.sub ⟨k,d⟩
      (singleton_subset_iff.mpr q.root) (mem_singleton_self e) (by simp [z])).symm
    have kp : 0 < M.r q.W := lt_of_le_of_lt (Nat.zero_le k) slack
    apply (not_le_of_gt kp)
    apply M.no_defect P q.outside q.L 0 v.near v.wrap v.gap
    intro t ht j
    have l := (q.bands t ht e).1.trans z
    have ne := mass_zero l j
    have out : q.outside t j = q.run t j := by
      unfold Trail.outside; rw [w0]; ext i; simp; grind
    have stopped := M.block (q.ok t ht j) (e:=e) (fun g =>
      h (M.add_one (q.bands _ ht) (q.ok _ ht) ne (Or.inr l) g))
    rw [w0,out,singleton_union,stopped,q.ok t ht j,zero_add]
  have forever (i : E) (m : i ∈ q.W) : 0 < w i := by
    by_cases ei : e=i
    · exact ei ▸ Nat.pos_of_ne_zero z
    exact Nat.pos_of_ne_zero (fun y =>
      u _ (singleton_subset_iff.mpr (q.sub m)) (by simp [ei])
        (singleton_nonempty i) (by simp [y]))
  have rigid : Rigid q.W q.inner k := by
    refine ⟨fun _ => inter_subset_right,?_,?_⟩
    · intro i m
      obtain ⟨j,p⟩ := mass_pos.mp ((s i).1.symm ▸ forever i m : 0 < mass X i)
      exact ⟨j,mem_inter.mpr ⟨p,m⟩⟩
    · intro j
      have eq : q.inner j = q.run q.L j ∩ q.W := by
        ext i; by_cases m : i ∈ q.W
        · simp [Trail.inner,fixed,m,q.fixed i m _ le_rfl j]
        · simp [Trail.inner,fixed,m]
      rw [eq,b]
  obtain ⟨h',t,es⟩ := M.sweep rigid v slack (by
    intro t ht j; rw [q.first t ht j]; exact q.ok t ht j)
  obtain ⟨i,m,v⟩ := q.witness es
  apply M.forced h q.root (q.rolled h' es.2.1) es.2.2.1 _ q.sub u ⟨k,d⟩ m v
  rw [q.unroll]
  exact es.2.2.2.1

end Rank
end Bamboo

