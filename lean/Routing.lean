import Budget

open Finset
namespace Bamboo

variable {E A : Type} [DecidableEq E] [DecidableEq A]

theorem Cost.transport {Y Z : Type} {C : Worlds A} {D : Worlds E}
    {G : Rank A → Y → Prop} {H : Rank E → Z → Prop} {b : ℕ}
    (t : Cost G C b) (minor : Rank E → Rank A) (tests : Finset A → Finset E)
    (pass : ∀ M, D M → C (minor M))
    (link : ∀ M, D M → ∀ x, M.Free (tests x) ↔ (minor M).Free x)
    (f : Y → Z) (h : ∀ M, D M → ∀ y, G (minor M) y → H M (f y)) :
    Cost H D b := by
  induction t generalizing D with
  | endAt y ok =>
    exact Cost.endAt (f y) (fun M m => h M m _ (ok _ (pass _ m)))
  | batch q budget _ ih =>
    apply Cost.batch (fun i => tests (q i)) budget
    intro ans
    apply ih ans
    · exact fun M m => ⟨pass M m.1,fun i => (link M m.1 _).symm.trans (m.2 i)⟩
    · exact fun M m => link M m.1
    · exact fun M m => h M m.1

def resource (m : ℕ) := Work m ((2*m+1)*(200*m))

theorem resource_le {m n : ℕ} (h : m ≤ n) : resource m ≤ resource n :=
  work_le h (Nat.mul_le_mul (by omega) (by omega))

def feasible (g : E → ℝ) (M : Rank E) :=
  ∀ B : Finset E, ∑ i ∈ B, g i ≤ M.r B

def Service (g : E → ℝ) (d : ℕ) (M : Rank E) (Y : Board ℕ E) :=
  M.fits Y ∧ Cycle d Y ∧ Often g Y

variable [Fintype E] {q s : ℕ} {g : E → ℝ}

/-- Oracle protocol for the trimmed instance. -/
theorem requests (qs : 1 < q) (size : 2*Fintype.card E < q) (ss : 3 ≤ s)
    (large : 100*Fintype.card E ≤ F s) (gp : ∀ i, 0 < g i) (gu : ∀ i, g i < 1) :
    Cost (Service g (F s)) (feasible g) (Work (Fintype.card E) (q * F s)) := by
  let N := q * F s
  have nq : 0 < q := by omega
  have np : 0 < N := Nat.mul_pos nq ((fpos 2).trans_le (fm 3 _ ss))
  have : NeZero N := ⟨Nat.ne_of_gt np⟩
  let b : ZMod N := (q:ZMod N) * F (s-1)
  by_cases possible : ∃ M, feasible g M
  · obtain ⟨R,c⟩ := possible
    have limX := (R.board qs size large gp c).2
    let w := fun i => cols q s (g i)
    have hard : Cost (Job (wheel N) w) (feasible g) (Work (Fintype.card E) N) := by
      rw [← congrArg (Work (Fintype.card E)) (ZMod.card N)]
      apply up_all (wheel N) size (by rw [ZMod.card]; exact dvd_mul_right _ _)
      · intro i _
        unfold w cols
        rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt qs]
        exact ⟨by decide,by decide⟩
      · rw [ZMod.card]; exact limX
      · intro M m B
        rw [ZMod.card]
        rcases B.eq_empty_or_nonempty with rfl | ne
        · simp
        exact (M.width_total qs large gp m B ne).le
    apply hard.transport (D:=feasible g) (H:=Service g (F s)) id id (fun _ h => h) (fun _ _ _ => Iff.rfl)
      (fun X t => X (-((t:ZMod N)*b)))
    rintro M _ X ⟨massX,indX⟩
    change Sheet (wheel N) (fun i => cols q s (g i)) X at massX
    have cycleN : (q:ZMod N) * F s = 0 := by
      rw [← Nat.cast_mul]; exact ZMod.natCast_self N
    refine ⟨fun j => indX _,?_,?_⟩
    · intro t
      have per : (F s:ZMod N)*b = 0 := by
        unfold b
        rw [← mul_assoc, mul_comm (F s:ZMod N), cycleN, zero_mul]
      dsimp only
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
      dsimp only
      rw [Nat.cast_add,add_mul,neg_add_rev,add_comm,← sub_eq_add_neg]
      exact y
  · exact Cost.endAt (fun _ => ∅) (fun M m => False.elim (possible ⟨M,m⟩))

theorem linear (gp : ∀ i, 0 < g i) (gu : ∀ i, g i < 1) :
    ∃ p : ℕ, 0 < p ∧ p ≤ 200 * Fintype.card E + 1 ∧
      Cost (Service g p) (feasible g) (resource (Fintype.card E)) := by
  rcases isEmpty_or_nonempty E with l | r
  · refine ⟨1,by decide,by omega,Cost.endAt (fun _ => ∅) ?_⟩
    exact fun M _ => ⟨fun _ => Nat.eq_zero_of_le_zero (M.cap ∅),fun _ => rfl,
      fun i => isEmptyElim i⟩
  have h := Fintype.card_pos (α:=E)
  obtain ⟨s,a,b,c⟩ := fibscale _ h
  exact ⟨F s,by omega,by omega,(requests (q:=2*Fintype.card E+1) (by omega)
    (by omega) a b gp gu).spare (work_le le_rfl (Nat.mul_le_mul_left _ c.le))⟩

end Bamboo

