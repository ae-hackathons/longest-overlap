import LengthEight.FivePairs
open List
namespace Overlap.Stars.Exchange
open Cuts
set_option maxHeartbeats 600000
variable {h y b u v w : W} {a m c d x p q i : Nat}

theorem align6 (cl : ClosedAt 7 w) (l : w.length = p+7) (hp : 0 < p)
    (k : u ∈ windows 5 w) :
    ∃ i, 0 < i ∧ i ≤ p ∧ ∀ j, j < 6 → w[i+j]? = u[j]? := by
  obtain ⟨i,o,rfl⟩ := mem_map.mp k
  have := mem_range.mp o
  obtain ⟨t,b,g⟩ := Stars.normalize (i:=i) (n:=6) cl l hp (by omega)
  by_cases e : t = 0
  · subst t
    exact ⟨p,hp,by omega,fun j hj => by
      rw [step cl l (by omega),getElem?_take_of_lt hj,getElem?_drop]
      simpa using g j hj⟩
  exact ⟨t,by omega,by omega,fun j hj => by rw [getElem?_take_of_lt hj,getElem?_drop,g _ hj]⟩

theorem six_common (ca : ClosedAt 7 y) (cb : ClosedAt 7 b)
    (ly : y.length = p+7) (lb : b.length = q+7) (hp : 0 < p) (hq : 0 < q)
    (i : u ∈ windows 5 y) (j : u ∈ windows 5 b) {n} (k : n+p+q ≤ 14) : Forces n y b := by
  intro r s l t
  obtain ⟨x,f,g,e⟩ := align6 ca ly hp i
  obtain ⟨z,o,d,v⟩ := align6 cb lb hq j
  have h := overlap (u:=x) (n:=6) ca cb ly lb d (by omega)
    (fun j h => (e j h).trans (v j h).symm) l
  have w := overlap (u:=z) (n:=6) cb ca lb ly g (by omega)
    (fun j h => (v j h).trans (e j h).symm) t
  omega

theorem shared_edge (cx : ClosedAt 7 y) (cb : ClosedAt 7 b)
    (ly : y.length = p+7) (lb : b.length = p+7) (hp : 0 < p)
    (k : u <:+: y) (t : u <:+: b) (l : u.length = p) : CommonEdge y b := by
  have e : Share y b p := by
    obtain ⟨x,r,rfl⟩ := k
    obtain ⟨z,s,rfl⟩ := t
    refine ⟨x.length,z.length,by simp [l],by simp [l],?_⟩
    intro i j
    simp only [append_assoc,getElem?_append_right (by omega : x.length ≤ x.length+i),
      getElem?_append_right (by omega : z.length ≤ z.length+i),Nat.add_sub_cancel_left,
      getElem?_append_left (by omega : i < u.length)]
  obtain ⟨i,j,a,b,k⟩ := normal_pair cx cb ly lb hp hp e
  exact edge cx cb ly lb hp a b k

theorem neighbors_check : [4,5].all (fun p =>
    let w := Cuts.cut (range p) 0
    (windows 6 w).all fun t => decide
      (t ++ (t.drop (7-p)).take 1 ∈ windows 7 w ∧
       (t.drop (p-1)).take 1 ++ t ∈ windows 7 w)) = true := by decide +kernel

theorem neighbors {n : Nat} (cl : ClosedAt 7 y) (l : y.length = n+7) (e : n = 4 ∨ n = 5)
    (s : u ∈ windows 6 y) :
    u ++ (u.drop (7-n)).take 1 ∈ windows 7 y ∧
    (u.drop (n-1)).take 1 ++ u ∈ windows 7 y := by
  obtain ⟨f,rfl⟩ := spell cl l (by omega)
  rw [winMap] at s
  obtain ⟨u,j,rfl⟩ := mem_map.mp s
  obtain ⟨a,b⟩ := of_decide_eq_true (all_eq_true.mp
    (all_eq_true.mp neighbors_check n (by simpa using e)) u j)
  rw [winMap]
  constructor
  · simpa only [map_append,map_drop,map_take] using mem_map_of_mem (f:=map f) a
  simpa only [map_append,map_drop,map_take] using mem_map_of_mem (f:=map f) b

def site (a m c d : Nat) : W := [a,m,c,d,a,m,c]
def tag (a m c : Nat) : Option Nat → W
  | none => [c,a,a,m,c]
  | some d => if m=c then [m,c,d,a,m] else [m,a,m,c,d]

def Tagged (a m c : Nat) (b : W) (k : Option Nat) :=
  ClosedAt 7 b ∧ b.length = 12 ∧ tag a m c k <:+: b ∧
    (k = none ↔ m ≠ a ∧ m ≠ c) ∧
    ∀ d, k = some d → ∃ u ∈ windows 5 (site a m c d), u ∈ windows 5 b

theorem six_per (cl : ClosedAt 7 b) (l : b.length = 12) (t : u ∈ windows 6 b) :
    u[0]? = u[5]? ∧ u[1]? = u[6]? := by
  obtain ⟨i,k,rfl⟩ := mem_map.mp t
  have := mem_range.mp k
  have r (j : Nat) (hj : j ≤ 1) : ((b.drop i).take 7)[j]? = ((b.drop i).take 7)[j+5]? := by
    rw [getElem?_take_of_lt (by omega : j < 7),getElem?_take_of_lt (by omega : j+5 < 7),
      getElem?_drop,getElem?_drop,show i+(j+5) = 5+(i+j) by omega,
      step (p:=5) cl l (by omega)]
  exact ⟨r 0 (by decide),r 1 (by decide)⟩

theorem diagonal (cl : ClosedAt 7 b) (l : b.length = 12)
    (t : [c,a,a,m,c,c,a] ∈ windows 6 b) :
    ∃ k, Tagged a m c b k ∧ (k = none ∨ k = some a ∨ k = some c) := by
  have i := (win_iff.mp t).2
  obtain ⟨r,s⟩ := neighbors (n:=5) cl l (.inr rfl) t
  by_cases e : m=c
  · subst m
    have v : [c,c,a,a,c,c] <:+: b :=
      (show [c,c,a,a,c,c] <:+: [c,c,a,a,c,c,c,a] from ⟨[],[c,a],rfl⟩).trans (win_iff.mp s).2
    refine ⟨some a,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · rw [tag,ite_eq_left rfl]
      exact (show [c,c,a,a,c] <:+: _ from ⟨[],[c],rfl⟩).trans v
    rintro j h
    obtain rfl := Option.some.inj h
    exact ⟨_,win_iff.mpr ⟨rfl,⟨[a],[],rfl⟩⟩,win_iff.mpr ⟨rfl,v⟩⟩
  by_cases g : m=a
  · subst m
    have v : [a,a,c,c,a,a] <:+: b :=
      (show [a,a,c,c,a,a] <:+: [c,a,a,a,c,c,a,a] from ⟨[c,a],[],rfl⟩).trans (win_iff.mp r).2
    refine ⟨some c,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · rw [tag,ite_eq_right e]
      exact (show [a,a,a,c,c] <:+: _ from ⟨[c],[a],rfl⟩).trans i
    rintro j h
    obtain rfl := Option.some.inj h
    exact ⟨_,win_iff.mpr ⟨rfl,⟨[],[c],rfl⟩⟩,win_iff.mpr ⟨rfl,v⟩⟩
  exact ⟨none,⟨cl,l,(show [c,a,a,m,c] <:+: _ from ⟨[],[c,a],rfl⟩).trans i,
    by simp [g,e],by simp⟩,.inl rfl⟩

theorem by_site (cl : ClosedAt 7 b) (l : b.length = 12) (t : u ∈ windows 6 b)
    (p : u ∈ windows 6 (Cuts.cut [a,m,c,d,a,m,c,x] 0)) :
    ∃ k, Tagged a m c b k ∧ (k = none ∨ k = some d ∨ k = some x) := by
  have i := (win_iff.mp t).2
  obtain ⟨r,s⟩ := six_per cl l t
  have o := places p
  simp only [mem_cons,not_mem_nil,or_false] at o
  rcases o with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have e : a = m := Option.some.inj r
    have f : m = c := Option.some.inj s
    subst a c
    refine ⟨some d,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · apply IsInfix.trans _ i
      rw [tag,ite_eq_left rfl]
      exact ⟨[m],[m],rfl⟩
    · rintro q e
      obtain rfl := Option.some.inj e
      refine ⟨[m,m,m,d,m,m],win_iff.mpr ⟨rfl,?_⟩,win_iff.mpr ⟨rfl,IsInfix.trans ?_ i⟩⟩
      · exact ⟨[],[m],rfl⟩
      exact ⟨[],[m],rfl⟩
  · have e : m = c := Option.some.inj r
    have f : c = x := Option.some.inj s
    subst x c
    refine ⟨some d,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · apply IsInfix.trans _ i
      rw [tag,ite_eq_left rfl]
      exact ⟨[],[m,m],rfl⟩
    · rintro q e
      obtain rfl := Option.some.inj e
      refine ⟨[m,m,d,a,m,m],win_iff.mpr ⟨rfl,?_⟩,win_iff.mpr ⟨rfl,IsInfix.trans ?_ i⟩⟩
      · exact ⟨[a],[],rfl⟩
      exact ⟨[],[m],rfl⟩
  · have e : c = x := Option.some.inj r
    have f : d = a := Option.some.inj s
    subst x d
    exact diagonal cl l t
  · have e : d = a := Option.some.inj r
    have f : a = m := Option.some.inj s
    subst d a
    refine ⟨some x,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · apply IsInfix.trans _ i
      by_cases g : m = c
      · subst c
        rw [tag,ite_eq_left rfl]
        exact ⟨[m,m],[],rfl⟩
      rw [tag,ite_eq_right g]
      exact ⟨[],[m,m],rfl⟩
    · rintro q e
      obtain rfl := Option.some.inj e
      refine ⟨[m,m,c,x,m,m],win_iff.mpr ⟨rfl,?_⟩,win_iff.mpr ⟨rfl,IsInfix.trans ?_ i⟩⟩
      · exact ⟨[],[c],rfl⟩
      exact ⟨[m],[],rfl⟩
  · have e : a = m := Option.some.inj r
    have f : m = c := Option.some.inj s
    subst a c
    refine ⟨some x,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · apply IsInfix.trans _ i
      rw [tag,ite_eq_left rfl]
      exact ⟨[m],[m],rfl⟩
    · rintro q e
      obtain rfl := Option.some.inj e
      refine ⟨[m,m,m,x,m,m],win_iff.mpr ⟨rfl,?_⟩,win_iff.mpr ⟨rfl,IsInfix.trans ?_ i⟩⟩
      · exact ⟨[],[m],rfl⟩
      exact ⟨[],[m],rfl⟩
  · have e : m = c := Option.some.inj r
    have f : c = d := Option.some.inj s
    subst d c
    refine ⟨some x,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · apply IsInfix.trans _ i
      rw [tag,ite_eq_left rfl]
      exact ⟨[],[m,m],rfl⟩
    · rintro q e
      obtain rfl := Option.some.inj e
      refine ⟨[m,m,x,a,m,m],win_iff.mpr ⟨rfl,?_⟩,win_iff.mpr ⟨rfl,IsInfix.trans ?_ i⟩⟩
      · exact ⟨[a],[],rfl⟩
      exact ⟨[],[m],rfl⟩
  · have e : c = d := Option.some.inj r
    have f : x = a := Option.some.inj s
    subst d x
    obtain ⟨k,q,j⟩ := diagonal cl l t
    exact ⟨k,q,j.imp_right Or.symm⟩
  · have e : x = a := Option.some.inj r
    have f : a = m := Option.some.inj s
    subst x a
    refine ⟨some d,⟨cl,l,?_,by simp,?_⟩,by simp⟩
    · apply IsInfix.trans _ i
      by_cases g : m = c
      · subst c
        rw [tag,ite_eq_left rfl]
        exact ⟨[m,m],[],rfl⟩
      rw [tag,ite_eq_right g]
      exact ⟨[],[m,m],rfl⟩
    · rintro q e
      obtain rfl := Option.some.inj e
      refine ⟨[m,m,c,d,m,m],win_iff.mpr ⟨rfl,?_⟩,win_iff.mpr ⟨rfl,IsInfix.trans ?_ i⟩⟩
      · exact ⟨[],[c],rfl⟩
      exact ⟨[m],[],rfl⟩
end Overlap.Stars.Exchange
