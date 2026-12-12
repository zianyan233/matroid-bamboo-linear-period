import Circle

namespace Bamboo

def F : ℕ → ℕ
| 0 => 0
| 1 => 1
| n+2 => F (n+1) + F n

theorem fsum (i : ℕ) : F (i+2) = F (i+1) + F i := rfl

theorem fpos (i : ℕ) : 0 < F (i+1) := by
  induction i with
  | zero => exact Nat.lt_succ_self _
  | succ i ih => rw [fsum]; omega

theorem fmono (i : ℕ) : F i ≤ F (i+1) := by
  cases i
  · exact Nat.zero_le _
  · rw [fsum]; omega

theorem fm (i j : ℕ) (h : i ≤ j) : F i ≤ F j :=
  monotone_nat_of_le_succ fmono h

theorem fibInd {P : ℕ → Prop} (a : P 0) (b : P 1)
    (c : ∀ i : ℕ, P i → P (i+1) → P (i+2)) (i : ℕ) : P i := by
  suffices P i ∧ P (i+1) from this.1
  induction i with
  | zero => exact ⟨a,b⟩
  | succ i h => exact ⟨h.2,c i h.1 h.2⟩

private theorem big (u : ℕ) (u2 : u ≤ 1) (i : ℕ) :
    50 * F (u+4) * F (i+6) < 97 * F (u+3+(i+4)) := by
  apply fibInd (P:=fun i => 50 * F (u+4) * F (i+6) < 97 * F (u+3+(i+4))) _ _ _ i
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp u2 with rfl | rfl <;> decide
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp u2 with rfl | rfl <;> decide
  · intro i h k
    rw [fsum (i+6),show u+3+(i+2+4) = u+3+(i+4)+2 by omega,
      fsum (u+3+(i+4)),Nat.mul_add,Nat.mul_add]
    rw [show u+3+(i+1+4) = u+3+(i+4)+1 by omega] at k
    exact Nat.add_lt_add k h

private theorem small (u : ℕ) (u2 : u ≤ 1) (n : ℕ) :
    50 * F (u+4) * (F (n+2)-1) < 97 * F (u+3+n) := by
  by_cases a : 4 ≤ n
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Nat.add_comm 4]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) (big u u2 i)
  have ns : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp u2 with rfl | rfl <;>
    rcases ns with rfl | rfl | rfl | rfl <;> decide

theorem envelope (k n : ℕ) :
    50 * F (k+4) * (F (n+2)-1) < 97 * F (k+3+n) := by
  apply fibInd (P:=fun k => 50 * F (k+4) * (F (n+2)-1) < 97 * F (k+3+n))
    (small 0 (by decide) n) (small 1 (by decide) n) _ k
  intro i h g
  rw [fsum (i+4),show i+2+3+n = i+3+n+2 by omega,fsum (i+3+n),
    Nat.mul_add,Nat.add_mul,Nat.mul_add]
  rw [show i+1+3+n = i+3+n+1 by omega] at g
  exact Nat.add_lt_add g h

section
variable {N : ℕ}

def orient (x y a b : ZMod N) : Prop := (x=a ∧ y= -b) ∨ (x= -a ∧ y=b)

theorem flip {x y a b : ZMod N} (h : orient x y b (b+a)) :
    orient (x+y) x a b := by
  rcases h with ⟨rfl,g⟩|⟨g,rfl⟩
  · right; refine ⟨?_,rfl⟩; rw [g]; ring
  · left; refine ⟨?_,g⟩; rw [g]; ring

theorem pair (q k n : ℕ) (h : (q:ZMod N)*F (k+3+n) = 0)
    (t : ZMod N) (ht : t = (q:ZMod N)*F (k+2+n)) :
    orient ((F (k+2):ZMod N)*t) ((F (k+1):ZMod N)*t) ((q:ZMod N)*F (n+1)) ((q:ZMod N)*F (n+2)) := by
  induction k generalizing n with
  | zero =>
    rw [show 0+3+n=n+3 by omega,fsum (n+1),Nat.cast_add,mul_add] at h
    rw [show 0+2+n=n+2 by omega] at ht
    right
    simpa only [show F (0+2)=1 by decide,show F (0+1)=1 by decide,
      Nat.cast_one,one_mul,ht] using And.intro (eq_neg_of_add_eq_zero_left h) (rfl : (q:ZMod N)*F (n+2) = _)
  | succ k ih =>
    have r := ih (n+1) (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact h)
      (by rw [← Nat.add_assoc, Nat.add_right_comm]; exact ht)
    rw [show n+1+2=n+3 by omega,fsum (n+1),Nat.cast_add,mul_add] at r
    rw [fsum (k+1),Nat.cast_add,add_mul]
    exact flip r

private theorem branches (q k n x y : ℕ) (t : ZMod N) (a b : ℕ)
    (u : F (k+3) = a+b)
    (xp : 0 < x) (yp : 0 < y) (xb : x ≤ F (n+2)) (yb : y ≤ F (n+2))
    (h : (a:ZMod N)*t = (q:ZMod N)*x)
    (g : (b:ZMod N)*t = -((q:ZMod N)*y))
    (p : 0 < q) : ∀ i < F (k+3), ∃ j < F (k+3), ∃ d : ℕ,
      0 < d ∧ d ≤ q * F (n+2) ∧ (i:ZMod N)*t + d = (j:ZMod N)*t := by
  intro i hi
  by_cases small : i < b
  · exact ⟨i+a,by omega,q*x,Nat.mul_pos p xp,
      Nat.mul_le_mul_left _ xb,by rw [Nat.cast_add,add_mul,h,Nat.cast_mul]⟩
  · refine ⟨i-b,by omega,q*y,Nat.mul_pos p yp,Nat.mul_le_mul_left _ yb,?_⟩
    rw [Nat.cast_sub (Nat.le_of_not_lt small),sub_mul,g,sub_neg_eq_add,Nat.cast_mul]

theorem jumps (q k n : ℕ) (p : 0 < q) (h : (q:ZMod N)*F (k+3+n) = 0)
    (t : ZMod N) (ht : t = (q:ZMod N)*F (k+2+n)) :
    ∀ i < F (k+3), ∃ j < F (k+3), ∃ d : ℕ,
      0 < d ∧ d ≤ q * F (n+2) ∧ (i:ZMod N)*t + d = (j:ZMod N)*t := by
  rcases pair q k n h t ht with ⟨a,b⟩ | ⟨a,b⟩
  · exact branches q k n (F (n+1)) (F (n+2)) t _ _ (fsum (k+1)) (fpos _) (fpos _) (fmono _) le_rfl a b p
  · exact branches q k n (F (n+2)) (F (n+1)) t _ _ ((fsum (k+1)).trans (Nat.add_comm _ _)) (fpos _) (fpos _) le_rfl (fmono _) b a p

end

theorem fibwindow {s d : ℕ} (sd : 3 ≤ s) (d2 : 2 ≤ d) :
    ∃ k n, s = k+3+n ∧ F (k+3) ≤ d ∧ (n = 0 ∨ d < F (k+4)) := by
  let X := (Finset.range (s+1)).filter (fun i => 3 ≤ i ∧ F i ≤ d)
  have ne : X.Nonempty := ⟨3,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
    (by omega),le_rfl,by exact d2⟩⟩
  let r := X.max' ne
  obtain ⟨lt,rt,fd⟩ := Finset.mem_filter.mp (X.max'_mem ne)
  replace lt : r < s+1 := Finset.mem_range.mp lt
  change 3 ≤ r at rt
  change F r ≤ d at fd
  refine ⟨r-3,s-r,by omega,by rwa [Nat.sub_add_cancel rt],?_⟩
  by_cases eq : r=s
  · exact .inl (by omega)
  right
  rw [show r - 3 + 4 = r+1 by omega]
  by_contra! w
  have ge : r+1 ≤ r := Finset.le_max' X (r+1)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by omega,w⟩)
  omega

theorem fibscale (m : ℕ) (p : 0 < m) :
    ∃ s, 3 ≤ s ∧ 100*m ≤ F s ∧ F s < 200*m := by
  have ge (i : ℕ) : i+1 ≤ F (i+2) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [fsum (i+1)]
      change i+1 ≤ F (i+1+1) at ih
      have := fpos i
      omega
  have ex : ∃ i, 100*m ≤ F i := ⟨100*m+2,by have := ge (100*m); omega⟩
  let i := Nat.find ex
  have h : 100*m ≤ F i := Nat.find_spec ex
  have l : 3 ≤ i := by
    by_contra! w
    have := fm i 2 (by omega)
    rw [show F 2 = 1 by decide] at this
    omega
  refine ⟨i,l,h,?_⟩
  have t : ¬ 100*m ≤ F (i-1) := Nat.find_min ex (by unfold i at *; omega)
  have v : F i = F (i-1) + F (i-2) := by
    have a := fsum (i-2)
    rw [show i-2+2=i by omega,show i-2+1=i-1 by omega] at a
    exact a
  have := fm (i-2) (i-1) (by omega)
  omega

end Bamboo

