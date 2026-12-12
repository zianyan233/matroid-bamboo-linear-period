import Stage
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

open Finset
namespace Bamboo
variable {E : Type} [DecidableEq E] {N : ℕ} [NeZero N]

omit [NeZero N] in
theorem spin (a : ZMod N) (k : ℕ) :
    (Equiv.addRight (1:ZMod N))^[k] a = a + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Nat.cast_succ,← add_assoc]
    rfl

def wheel (N : ℕ) [NeZero N] : Clock (ZMod N) where
  prev := Equiv.addRight 1
  full := by
    intro a b
    exact ⟨(b-a).val,by rw [ZMod.card]; apply ZMod.val_lt,by
      rw [spin,ZMod.natCast_zmod_val]; ring⟩

variable {X : Board (ZMod N) E} {e : E} {z : ZMod N}

/-- From the unique empty-to-occupied edge, all occupied columns occur
in the initial stretch of the cyclic reading order. -/
theorem initial (h : Arc (wheel N) X e) (a : endpoint (wheel N) X e z)
    {s d : ℕ} (p : 0 < s) (sd : s ≤ d) (dn : d < N) (b : e ∈ X (z+d)) :
    e ∈ X (z+s) := by
  induction d, sd using Nat.le_induction with
  | base => exact b
  | succ d hd ih =>
    apply ih (by omega)
    by_contra q
    have ep : e ∈ X ((wheel N).prev (z+d)) := by
      change e ∈ X (z + d + (1:ZMod N))
      simpa only [Nat.cast_succ,add_assoc] using b
    have r := h z _ a.1 a.2 ep q
    have u : (d : ZMod N) = 0 := add_left_cancel (r.symm.trans (add_zero _).symm)
    have t := ZMod.val_cast_of_lt (n:=N) (a:=d) (by omega)
    rw [u,ZMod.val_zero] at t
    omega

theorem consecutive (h : Arc (wheel N) X e) (a : endpoint (wheel N) X e z)
    {b : ℕ} (l : b < mass X e) : e ∈ X (z+1+b) := by
  by_contra v
  let S := univ.filter (fun j => e ∈ X j)
  have sub : S ⊆ (range b).image (fun t : ℕ => z+1+t) := by
    intro y hy
    have g := (mem_filter.mp hy).2
    let d := (y-z).val
    have eq : z + (d:ZMod N) = y := by unfold d; rw [ZMod.natCast_zmod_val]; ring
    have dn : d < N := ZMod.val_lt _
    have pos : 0 < d := by
      by_contra! q
      rw [Nat.eq_zero_of_le_zero q,Nat.cast_zero,add_zero] at eq
      exact a.2 (eq.symm ▸ g)
    have cap : d ≤ b := by
      by_contra! t
      have k := initial h a (s:=b+1) (by omega) t dn (eq.symm ▸ g)
      apply v
      rw [Nat.cast_succ,add_comm (b:ZMod N),← add_assoc] at k
      exact k
    refine mem_image.mpr ⟨d-1,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub pos,Nat.cast_one]
    exact (by ring : z+1+((d:ZMod N)-1) = z+d).trans eq
  have count := (card_le_card sub).trans card_image_le
  rw [card_range] at count
  rw [mass,sum_boole,Nat.cast_id] at l
  exact not_lt_of_ge count l

/-- A finite set of sample points has no circular gap above A as soon
as every point has a strictly positive short step to another sample. -/
theorem cover {m A : ℕ} (f : ℕ → ZMod N) (p : 0 < m)
    (jump : ∀ i < m, ∃ j < m, ∃ b : ℕ, 0 < b ∧ b ≤ A ∧ f i + b = f j)
    (x : ZMod N) : ∃ i < m, ∃ d : ℕ, d < A ∧ x - f i = d := by
  obtain ⟨i,hi,lo⟩ := exists_min_image (range m)
    (fun j => (x - f j).val) ⟨0,mem_range.mpr p⟩
  refine ⟨i,mem_range.mp hi,(x-f i).val,?_,(ZMod.natCast_zmod_val _).symm⟩
  by_contra! g
  obtain ⟨j,hj,b,bp,ba,eq⟩ := jump i (mem_range.mp hi)
  have nl := lo j (mem_range.mpr hj)
  have ct : (x-f i).val < N := ZMod.val_lt _
  have d : (((x-f i).val - b : ℕ) : ZMod N) = x-f j := by
    rw [Nat.cast_sub (ba.trans g),ZMod.natCast_zmod_val,← eq]; ring
  have u := ZMod.val_cast_of_lt (a:=(x-f i).val-b) (n:=N) (by omega)
  rw [d] at u
  omega

/-- Run the samples in the reverse direction. Every translate has an
occurrence for any row whose length reaches the gap bound. -/
theorem hits {m A : ℕ} (f : ℕ → ZMod N) (p : 0 < m)
    (jump : ∀ i < m, ∃ j < m, ∃ b : ℕ, 0 < b ∧ b ≤ A ∧ f i + b = f j)
    (bp : 0 < A) (h : Arc (wheel N) X e) (hm : A ≤ mass X e) (lt : mass X e < N)
    (t : ZMod N) : ∃ i < m, e ∈ X (t-f i) := by
  obtain ⟨z,a⟩ := edge (bp.trans_le hm) (by rw [ZMod.card]; exact lt) (wheel N)
  obtain ⟨i,u,d,small,equal⟩ := cover f p jump (t-(z+1))
  refine ⟨i,u,?_⟩
  rw [show t-f i = z+1+d by rw [← equal]; ring]
  exact consecutive h a (small.trans_le hm)

end Bamboo

