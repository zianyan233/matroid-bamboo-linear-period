import Propagation

open Finset
namespace Bamboo
variable {E J : Type} [DecidableEq E] [Fintype J]

/-- Movie frames record a forward delay of the outside arcs, each
element delayed exactly once. Consecutive individual columns have
at most one contact. -/
structure Movie (P : Clock J) (W : Finset E) (O : ℕ → J → Finset E) (L : ℕ) : Prop where
  near : ∀ t < L, ∀ j, Near (O t j) (O (t+1) j)
  wrap : ∀ j, O L j = O 0 (P.prev j)
  gap : ∀ i : E, ∃ j, i ∉ O 0 j
  separate : ∀ t ≤ L, ∀ j, Disjoint W (O t j)

structure Rigid (W : Finset E) (B : J → Finset E) (k : ℕ) : Prop where
  inside : ∀ j, B j ⊆ W
  every : ∀ i ∈ W, ∃ j, i ∈ B j
  level : ∀ j, (B j).card = k

def roll (P : Clock J) (B : J → Finset E) (h : ℕ) (j : J) := B (P.prev^[h] j)
def box (P : Clock J) (B : J → Finset E) (O : ℕ → J → Finset E)
    (h t : ℕ) (j : J) := roll P B h j ∪ O t j

variable {P : Clock J} {W : Finset E} {B : J → Finset E} {k L : ℕ}
    {O : ℕ → J → Finset E}

theorem Rigid.card (u : Rigid W B k) (v : Movie P W O L)
    (h : ℕ) {t : ℕ} (ht : t ≤ L) (j : J) :
    (box P B O h t j).card = k + (O t j).card := by
  exact (card_union_of_disjoint ((v.separate t ht j).mono_left (u.inside _))).trans
    (congrArg (· + (O t j).card) (u.level _))

theorem Movie.link (v : Movie P W O L) (B : J → Finset E) (h : ℕ) (j : J) :
    box P B O (h+1) L j = box P B O h 0 (P.prev j) := by
  rw [box,box,roll,roll,v.wrap,Function.iterate_succ_apply]

namespace Rank
variable (M : Rank E)

def Escape (P : Clock J) (B : J → Finset E) (O : ℕ → J → Finset E) (L h t : ℕ) : Prop :=
  h < Fintype.card J ∧ t ≤ L ∧
  (∀ j, M.Free (box P B O h t j)) ∧
  (∀ j, M.Free (box P B O (h+1) t j)) ∧
  ∃ j i, i ∈ roll P B (h+1) j ∧ i ∉ roll P B h j ∧ M.Free (insert i (box P B O h t j))

theorem lock (u : Rigid W B k) (v : Movie P W O L) {h t : ℕ}
    (hh : h < Fintype.card J) (ht : t ≤ L)
    (x : ∀ j, M.Free (box P B O h t j)) (y : ∀ j, M.Free (box P B O (h+1) t j))
    (deny : ¬ M.Escape P B O L h t) (j : J) :
    M.Flat (box P B O h t j) (box P B O (h+1) t j) := by
  refine M.closure ?_ (x j) (y j) ((u.card v h ht j).trans (u.card v (h+1) ht j).symm)
  intro i hi
  by_cases a : i ∈ box P B O h t j
  · rw [insert_eq_of_mem a]
  have b := (mem_union.mp hi).resolve_right (fun m => a (mem_union_right _ m))
  exact M.block (x j) (fun add => deny ⟨hh,ht,x,y,j,i,b,fun m => a (mem_union_left _ m),add⟩)

theorem next_frame (u : Rigid W B k) (v : Movie P W O L) {h : ℕ}
    (hh : h < Fintype.card J)
    (ok : ∀ t ≤ L, ∀ j, M.Free (box P B O h t j))
    (deny : ∀ t, ¬ M.Escape P B O L h t) :
    ∀ t ≤ L, ∀ j, M.Free (box P B O (h+1) t j) := by
  have undo : ∀ d ≤ L, ∀ j, M.Free (box P B O (h+1) (L-d) j) := by
    intro d hd
    induction d with
    | zero =>
      intro j
      rw [Nat.sub_zero,v.link]
      exact ok 0 (Nat.zero_le _) _
    | succ d ih =>
      let t := L-(d+1)
      have low : t < L := by unfold t; omega
      have e : L-d = t+1 := by unfold t; omega
      rw [e] at ih
      have a := ih (by omega)
      intro j
      apply M.rank_switch (M.lock u v hh low (ok _ low) a (deny _) j) (a j)
        ((u.level _).trans (u.level _).symm)
        ((v.separate _ low.le j).mono_left (u.inside _))
        ((v.separate _ low.le j).mono_left (u.inside _))
        (v.near _ low j).flip (ok _ low.le j)
  intro t ht
  simpa only [Nat.sub_sub_self ht] using undo (L-t) (Nat.sub_le _ _)

/-- A whole blocked turn necessarily creates a set W carrying at least
D·r(W) units of length. Thus an admissible boundary opens in some tested
chart under strict slack. -/
theorem sweep [Nonempty J] (u : Rigid W B k) (v : Movie P W O L)
    (slack : k < M.r W)
    (start : ∀ t ≤ L, ∀ j, M.Free (box P B O 0 t j)) :
    ∃ h t, M.Escape P B O L h t := by
  by_contra! deny
  have ok : ∀ h ≤ Fintype.card J, ∀ t ≤ L, ∀ j, M.Free (box P B O h t j) := by
    intro h hh
    induction h with
    | zero => exact start
    | succ h ih => exact M.next_frame u v hh (ih (by omega)) (deny h)
  apply (not_le_of_gt slack)
  apply M.no_defect P O L k v.near v.wrap v.gap
  intro t ht j
  have steady : ∀ h ≤ Fintype.card J, M.Flat (box P B O 0 t j) (box P B O h t j) := by
    intro h hh
    induction h with
    | zero => exact fun _ => rfl
    | succ h ih =>
      have e := M.lock u v hh ht (ok h (by omega) t ht) (ok _ hh t ht) (deny h t) j
      exact fun Z => (ih (by omega) Z).trans (e Z)
  have all : M.Halt (box P B O 0 t j) W := by
    intro i hi
    obtain ⟨p,u'⟩ := u.every _ hi
    obtain ⟨h,hh,r⟩ := P.full j p
    have q : i ∈ box P B O h t j := mem_union_left _ (show i ∈ roll P B h j by
      rw [roll,r]; exact u')
    have eq := steady _ hh.le
    have one := eq {i}
    have none := eq ∅
    simp only [union_singleton,insert_eq_of_mem q] at one
    simpa using one.trans ((by simpa using none.symm) :
      M.r (box P B O h t j) = M.r (box P B O 0 t j))
  have wide := M.graft all
  have ee : box P B O 0 t j ∪ W = W ∪ O t j := by
    have sub : roll P B 0 j ⊆ W := u.inside _
    unfold box
    ext i; simp; grind
  rw [ee] at wide
  exact wide.trans ((start t ht j).trans (u.card v 0 ht j))

end Rank
end Bamboo

