import Heights

open Finset
namespace Bamboo
variable {E : Type} [DecidableEq E]

def Cycle (p : ℕ) (Y : Board ℕ E) := ∀ t : ℕ, Y (t+p) = Y t

def Often (g : E → ℝ) (Y : Board ℕ E) :=
  ∀ i, ∃ d : ℕ, d*g i < 2 ∧ ∀ t : ℕ, ∃ j < d, i ∈ Y (t+j)

namespace Rank
variable [Fintype E] (M : Rank E) {q s : ℕ} {g : E → ℝ}

theorem read (qs : 1 < q) (size : 2*Fintype.card E < q) (ss : 3 ≤ s)
    (large : 100*Fintype.card E ≤ F s) (gp : ∀ i, 0 < g i) (gu : ∀ i, g i < 1)
    (cap : ∀ A : Finset E, ∑ i ∈ A, g i ≤ M.r A) :
    ∃ Y : Board ℕ E, M.fits Y ∧ Cycle (F s) Y ∧ Often g Y := by
  let N := q * F s
  have nq : 0 < q := by omega
  have np : 0 < N := Nat.mul_pos nq ((fpos 2).trans_le (fm 3 _ ss))
  have : NeZero N := ⟨Nat.ne_of_gt np⟩
  obtain ⟨⟨X,massX,indX⟩,limX⟩ := M.board qs size large gp cap
  let b : ZMod N := (q:ZMod N) * F (s-1)
  have cycleN : (q:ZMod N) * F s = 0 := by
    rw [← Nat.cast_mul]; exact ZMod.natCast_self N
  let Y (t : ℕ) := X (-((t:ZMod N)*b))
  refine ⟨Y,fun j => indX _,?_,?_⟩
  · intro t
    have per : (F s:ZMod N)*b = 0 := by
      unfold b
      rw [← mul_assoc, mul_comm (F s:ZMod N), cycleN, zero_mul]
    dsimp only [Y]
    rw [Nat.cast_add,add_mul,per,add_zero]
  · intro i
    obtain ⟨d,d2,small,largeD⟩ := window_size (gp i) (gu i)
    obtain ⟨k,n,eq,fits,ok⟩ := fibwindow ss d2
    have ht : b = (q:ZMod N) * F (k+2+n) := by
      unfold b; rw [show s-1 = k+2+n by omega]
    have hr := reach (gp i) ss eq largeD ok
    have bound : q * F (n+2) ≤ mass X i := by
      rw [(massX i).1]
      exact (Nat.mul_le_mul_left _ hr).trans (Nat.le_succ _)
    have stop : mass X i < N := by rw [(massX i).1]; apply limX
    refine ⟨d,small,?_⟩
    intro t
    obtain ⟨j,hj,y⟩ := hits (fun u : ℕ => (u:ZMod N)*b)
      (fpos (k+2)) (jumps q k n nq (by rw [← eq]; exact cycleN) b ht)
      (Nat.mul_pos nq (fpos _)) (massX i).2 bound stop (-((t:ZMod N)*b))
    refine ⟨j,hj.trans_le fits,?_⟩
    unfold Y
    rw [Nat.cast_add,add_mul,neg_add_rev,add_comm,← sub_eq_add_neg]
    exact y

theorem trimmed (gp : ∀ i, 0 < g i) (gu : ∀ i, g i < 1)
    (cap : ∀ A : Finset E, ∑ i ∈ A, g i ≤ M.r A) :
    ∃ p : ℕ, 0 < p ∧ p ≤ 200 * Fintype.card E + 1 ∧
      ∃ Y : Board ℕ E, M.fits Y ∧ Cycle p Y ∧ Often g Y := by
  rcases isEmpty_or_nonempty E with l | r
  · refine ⟨1,by decide,by omega,fun _ => ∅,?_,fun _ => rfl,fun i => isEmptyElim i⟩
    exact fun _ => (Nat.eq_zero_of_le_zero (M.cap ∅))
  have h := Fintype.card_pos (α:=E)
  obtain ⟨s,a,b,c⟩ := fibscale _ h
  exact ⟨F s,by omega,by omega,M.read (q:=2*Fintype.card E+1) (by omega)
    (by omega) a b gp gu cap⟩
end Rank
end Bamboo

