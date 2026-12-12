import Protocol

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype E] [Fintype J] [DecidableEq J] [Nonempty J]
  {C : Worlds E} {w : E → ℕ} {P : Clock J} {X : Board J E}
  {H W : Finset E} {e : E} {L : ℕ} {T : ℕ → Board J E}

def InnerCost (E J : Type) [Fintype E] [Fintype J] :=
  (Fintype.card E+1)*unit E J

theorem inner (a : e ∈ W) (sub : W ⊆ H) (u : Untied H e w (Fintype.card J))
    (wind : Fintype.card J ∣ ∑ i ∈ W, w i)
    (s : Sheet P w X)
    (ok : ∀ M, C M → M.fits X ∧ M.fits (shift P W X) ∧ ∃ i ∈ W, M.admissible P X i) :
    Cost (Job P (plus w e)) C (InnerCost E J) := by
  have sz : (W.card+1)*unit E J+0 ≤ InnerCost E J := by
    rw [add_zero]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (card_le_univ W))
  apply Cost.spare _ sz
  apply machine a s (fun M h => (ok M h).1)
  intro A part B l Y log
  apply Cost.endAt X
  intro M m
  obtain ⟨_,dest,i,memb,step⟩ := ok M (part M m)
  obtain ⟨q,_,_,_,_⟩ := log M m
  have last : M.fits (shift P q.W (q.run q.L)) := by rw [q.finish]; exact dest
  obtain ⟨k,_,b⟩ := M.stalled_count (q.bands _ le_rfl) (q.ok _ le_rfl) last q.stuck
  have eq := u.minimal sub wind q.sub q.root ⟨k,b⟩
  have ll := q.count
  rw [eq] at ll
  have t : q.run q.L = X := by rw [show q.L=0 by omega,q.start]
  exact False.elim (q.stuck i (eq.symm ▸ memb) (by rwa [t]))

omit [Fintype E] [DecidableEq J] in
theorem unlocked {M : Rank E} (q : M.Trail P w e X H) (s : Sheet P w X)
    (short : ∀ i, w i < Fintype.card J)
    (all : ∀ j, X j ⊆ H) (u : Untied H e w (Fintype.card J))
    (strict : ∀ A ⊆ H, e ∈ A → ∑ i ∈ A, w i < Fintype.card J * M.r A)
    (absent : w e = 0 → ∀ t ≤ q.L, ∀ j, ¬ M.Free (insert e (q.run t j))) :
    (Fintype.card J ∣ ∑ i ∈ q.W, w i) ∧
      ∃ h t, M.Escape P q.inner q.outside q.L h t := by
  have last : M.fits (shift P q.W (q.run q.L)) := by
    rw [q.finish]; intro j; rw [shift_all P all j]; have a := q.ok 0 (Nat.zero_le _); rw [q.start] at a; apply a
  obtain ⟨k,b,d⟩ := M.stalled_count (q.bands _ le_rfl) (q.ok _ le_rfl) last q.stuck
  refine ⟨⟨k,d⟩,?_⟩
  have slack : k < M.r q.W := by
    have t := strict _ q.sub q.root
    rw [d] at t
    exact Nat.lt_of_mul_lt_mul_left t
  have v := q.movie s short all
  by_cases z : w e = 0
  · have w0 : q.W = {e} := (u.minimal q.sub ⟨k,d⟩
      (singleton_subset_iff.mpr q.root) (mem_singleton_self e) (by simp [z])).symm
    have kp : 0 < M.r q.W := lt_of_le_of_lt (Nat.zero_le k) slack
    exfalso
    apply (not_le_of_gt kp)
    apply M.no_defect P q.outside q.L 0 v.near v.wrap v.gap
    intro t ht j
    have l := (q.bands t ht e).1.trans z
    have ne := mass_zero l j
    have out : q.outside t j = q.run t j := by
      unfold Rank.Trail.outside; rw [w0]; ext i; simp; grind
    have stopped := M.block (q.ok t ht j) (absent z t ht j)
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
        · simp [Rank.Trail.inner,fixed,m,q.fixed i m _ le_rfl j]
        · simp [Rank.Trail.inner,fixed,m]
      rw [eq,b]
  exact M.sweep rigid v slack (by intro t ht j; rw [q.first t ht j]; exact q.ok t ht j)

abbrev Table (E J : Type) [Fintype E] [Fintype J] :=
  Fin (Fintype.card J) × Fin (Fintype.card E+1) × J × Option (Option E)

def panel (P : Clock J) (B : Board J E) (O : ℕ → Board J E)
    (r : Table E J) : Finset E :=
  let (h,t,j,u) := r
  match u with
  | none => box P B O h.val t.val j
  | some none => box P B O (h.val+1) t.val j
  | some (some i) => insert i (box P B O h.val t.val j)

def tick (P : Clock J) (B : Board J E) (L : ℕ)
    (answer : Table E J → Prop) (h : Fin (Fintype.card J))
    (t : Fin (Fintype.card E+1)) : Prop :=
  t.val ≤ L ∧ (∀ j, answer (h,t,j,none)) ∧ (∀ j, answer (h,t,j,some none)) ∧
  ∃ j i, i ∈ roll P B (h.val+1) j ∧ i ∉ roll P B h.val j ∧
    answer (h,t,j,some (some i))

omit [DecidableEq J] [Nonempty J] in
theorem tick_iff {M : Rank E} {B : Board J E} {O : ℕ → Board J E}
    {answer : Table E J → Prop} {h : Fin (Fintype.card J)} {t : Fin (Fintype.card E+1)}
    (r : ∀ i, M.Free (panel P B O i) ↔ answer i) :
    tick P B L answer h t ↔ M.Escape P B O L h.val t.val := by
  simp only [tick,← r,panel,Rank.Escape,h.isLt,true_and]

def oneCost (E J : Type) [Fintype E] [Fintype J] :=
  InnerCost E J + (Fintype.card J * ((Fintype.card E+1) *
    (Fintype.card J * (Fintype.card E+2))) + InnerCost E J)

theorem probe (s : Sheet P w X) (f : ∀ M, C M → M.fits X)
    (short : ∀ i, w i < Fintype.card J) (a : e ∈ H)
    (all : ∀ j, X j ⊆ H) (u : Untied H e w (Fintype.card J))
    (strict : ∀ M, C M → ∀ A ⊆ H, e ∈ A → ∑ i ∈ A, w i < Fintype.card J * M.r A) :
    Cost (Job P (plus w e)) C (oneCost E J) := by
  have adj : (H.card+1)*unit E J ≤ InnerCost E J :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (card_le_univ H))
  apply Cost.spare _ (Nat.add_le_add_right adj _)
  apply machine a s f
  intro A part W L T log
  let B := fixed X W
  let O := fun t j => T t j \ W
  apply Cost.batch (panel P B O) (d:=InnerCost E J)
    (by simp only [Table,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]; exact le_rfl)
  intro reply
  by_cases hit : ∃ h t, tick P B L reply h t
  · obtain ⟨h,t,good⟩ := hit
    let D := branch A (panel P B O) reply
    by_cases pop : ∃ M, D M
    · obtain ⟨M,m⟩ := pop
      obtain ⟨q,rfl,rfl,rfl,absent⟩ := log M m.1
      have es := (tick_iff m.2).mp good
      have wind := (unlocked q s short all u (strict M (part M m.1)) absent).1
      apply inner q.root q.sub u wind (q.rolled h.val es.2.1)
      intro M' m'
      obtain ⟨q',w',l',t',_⟩ := log M' m'.1
      have es' := (tick_iff m'.2).mp good
      change M'.Escape P (fixed X q.W) (fun t j => q.run t j \ q.W) q.L _ _ at es'
      rw [← w',← l',← t'] at es'
      rw [show q.inner = q'.inner from by unfold Rank.Trail.inner; rw [w'],
          show q.outside = q'.outside from by unfold Rank.Trail.outside; rw [t',w'],← w',
          q'.unroll]
      exact ⟨es'.2.2.1,es'.2.2.2.1,q'.witness es'⟩
    · apply Cost.endAt X
      exact fun M m => False.elim (pop ⟨M,m⟩)
  · apply Cost.endAt X
    intro M m
    obtain ⟨q,rfl,rfl,rfl,absent⟩ := log M m.1
    obtain ⟨_,h,t,v⟩ := unlocked q s short all u (strict M (part M m.1)) absent
    have tl : t ≤ q.L := v.2.1
    have ct := q.count
    have he := card_le_univ H
    exact False.elim (hit ⟨⟨h,v.1⟩,⟨t,by omega⟩,(tick_iff m.2).mpr v⟩)

end Bamboo

