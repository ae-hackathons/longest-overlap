import LengthEight.Exchange
open List
namespace Overlap.Stars.Exchange
variable {a b : Account} {v x y z : W} {n : Nat}

/-- Lower bound for the sum of the two maximum directional overlaps. -/
def Forces (n : Nat) (x y : W) := ∀ p q, Bound p x y → Bound q y x → n ≤ p+q

theorem Forces.symm (s : Forces n x y) : Forces n y x :=
  fun p q a b => by have := s q p b a;omega

theorem touching (m : Meets x y) (l : x.length+y.length+n ≤ 28) : Forces n x y := by
  intro r t i j
  obtain ⟨ha,hb,u,k,⟨p,q,e⟩,⟨v,z,f⟩⟩ := m
  rw [←e] at ha i j l
  rw [←f] at hb i j l
  have h := through ha hb k i
  have g := through hb ha k j
  simp only [length_append,k] at l
  omega

theorem nearby {p q i d : Nat} (cx : ClosedAt 7 x) (cy : ClosedAt 7 y)
    (lx : x.length = p+7) (ly : y.length = q+7)
    (px : 0 < p) (py : 0 < q) (s : Spot z x i) (t : Spot z y (i+d))
    (hd : d ≤ 1) (lim : n+p+q ≤ 14) : Forces n x y := by
  intro r k first second
  obtain ⟨u,lu,f⟩ := leftAlign cx lx px s
  obtain ⟨v,lv,kv,g⟩ := rightAlign cy ly py t
  have eq : ∀ j, j < 7-d → x[u+d+j]? = y[v+j]? := by
    intro j hj
    rw [Nat.add_assoc,f _ (by omega),g _ (by omega),Nat.add_assoc]
  have a1 := overlap cx cy lx ly kv (by omega) eq first
  have a2 := overlap cy cx ly lx (u:=v) (v:=u+d) (n:=7-d) (by omega) (by omega)
    (fun j m => (eq j m).symm) second
  omega

theorem quietL (f : Sign) (e : a.l < 3) : fee f (selectL a) = 0 := by
  simp [selectL, active, Nat.not_le.mpr e, fee]
theorem quietR (f : Sign) (e : a.r < 3) : fee f (selectR a) = 0 := by
  simp [selectR, active, Nat.not_le.mpr e, fee]

theorem direct (h : a.cost+b.cost = 5) (k : 3 ≤ v.length)
    (s : v <:+ a.word) (p : v <+: b.word) (t : v.length = cap a b) :
    Credit [a,b] 32 := by
  unfold Account.cost at h
  unfold cap at t
  have u : a.r = v.length ∨ b.l = v.length := by omega
  rcases u with e|e
  · refine ⟨fun w => w = v,fun _ => False,?_,by simp,by simp,?_⟩
    · rintro _ rfl
      exact ⟨b,by simp,by unfold Account.cost;omega,p⟩
    intro f j _
    have g : active a.r = true := by simp [active];omega
    have d : right a = v := by unfold right;rw [e];exact (suffix_iff_eq_drop.mp s).symm
    have r : fee f (selectR a) = 2 := by simp [selectR,g,fee,d,price,j v rfl]
    simp only [bank,map_cons,map_nil,sum_cons,sum_nil,weight,Account.cost,r,
      quietL (a:=a) f (by omega),quietL (a:=b) f (by omega),quietR (a:=b) f (by omega)]
    omega
  · refine ⟨fun _ => False,fun w => w = v,by simp,?_,by simp,?_⟩
    · rintro _ rfl
      exact ⟨a,by simp,by unfold Account.cost;omega,s⟩
    intro f _ j
    have g : active b.l = true := by simp [active];omega
    have d : left b = v := by unfold left;rw [e];exact (prefix_iff_eq_take.mp p).symm
    have r : fee f (selectL b) = -2 := by simp [selectL,g,fee,d,price,j v rfl]
    simp only [bank,map_cons,map_nil,sum_cons,sum_nil,weight,Account.cost,r,
      quietL (a:=a) f (by omega),quietR (a:=b) f (by omega),quietR (a:=a) f (by omega)]
    omega

theorem tight (h : a.cost+b.cost = 5) (k : 3 ≤ cap a b)
    (o : Forces 5 a.word b.word) (s : Safe a b) : Credit [a,b] 32 := by
  apply Classical.byContradiction
  intro r
  have p : Bound (cap a b-1) a.word b.word := by
    intro v i j
    have u := s.1 v i j
    by_cases e : v.length = cap a b
    · exact False.elim (r (direct h (by omega) i j e))
    omega
  have := o _ _ p s.2
  have := caps a b
  omega

theorem five (o : Forces 5 a.word b.word) (s : Safe a b) : Credit [a,b] 32 := by
  have := o _ _ s.1 s.2
  have := caps a b
  by_cases h : a.cost+b.cost = 5
  · by_cases k : 3 ≤ cap a b
    · exact tight h k o s
    exact (tight (a:=b) (b:=a) (by omega) (by omega) o.symm s.symm).perm (Perm.swap ..)
  apply plain
  intro f
  have := floor_weight f a
  have := floor_weight f b
  simp [bank]
  omega

end Overlap.Stars.Exchange
