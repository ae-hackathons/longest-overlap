import LengthEight.Coincide
open List
namespace Overlap.Stars.Passage
variable {I L M : Bag} {x y z a b v : W} {d : Nat}

theorem Opposite.unique (p : Opposite x y) (q : Opposite x z) : y = z := by
  have e := p.xy.symm.trans q.xy
  have f := p.yx.trans q.yx.symm
  have h := p.ly
  have l := q.ly
  have k := congrArg (take 2) e
  simp only [take_take,Nat.min_eq_left (by decide : 2 ≤ 6)] at k
  rw [←take_append_drop 2 y,←take_append_drop 2 z,k,f]

theorem separate (sx : Sound x) (sz : Sound z)
    (o : Opposite x y) (no : ¬CommonEdge x z) (ny : ¬CommonEdge y z)
    (b : Both 6 x z) : ¬Close x z := by
  intro c
  have k := o.unique (close_opposite sx sz c no b)
  subst z
  exact ny ⟨y,win_iff.mpr ⟨o.ly,⟨[],[],by simp⟩⟩,win_iff.mpr ⟨o.ly,⟨[],[],by simp⟩⟩⟩

theorem periodic_join (p : Cycle 4 (a++v)) (q : Cycle 4 (v++b))
    (m : a.length = 2) (l : v.length = 6) (r : b.length = 2) : Cycle 4 (a++v++b) := by
  have f : ∀ t, t < 10 → (a++v++b)[t]? = (a++v++b)[2+t%4+2]? := by
    intro t h
    by_cases k : t < 8
    · rw [getElem?_append_left (by simp [m,l,k] : t < (a++v).length),
        getElem?_append_left (by simp [m,l];omega : 2+t%4+2 < (a++v).length)]
      exact p _ _ (by simp [m,l,k]) (by simp [m,l];omega) (by omega)
    rw [append_assoc,getElem?_append_right (by omega : a.length ≤ t),
      getElem?_append_right (by omega : a.length ≤ 2+t%4+2)]
    exact q _ _ (by simp [l,r];omega) (by simp [l,r];omega) (by omega)
  intro i j u w e
  simp only [length_append,m,l,r] at u w
  rw [f i u,f j w,e]

theorem sound10 (p : Cycle 4 x) (l : x.length = 10)
    (n : x.take 8 ≠ (x.drop 2).take 8) :
    (windows 7 x).Nodup ∧ ¬Cycle 3 x := by
  have aux (i : Nat) (k : i ≤ 1) (e : (x.drop i).take 8 = (x.drop (i+1)).take 8) : False := by
    have f : ∀ t, t < 8 → x[i+t]? = x[i+1+t]? := by
      intro t lt
      have := congrArg (fun w => w[t]?) e
      simpa only [getElem?_take_of_lt lt,getElem?_drop] using this
    have g : ∀ t, t < 10 → x[t]? = x[i]? := by
      intro t u
      have r := p t (i+(t+4-i)%4) (by omega) (by omega) (by omega)
      rw [r]
      generalize h : (t+4-i)%4 = j
      rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl
      · rfl
      · exact (f 0 (by decide)).symm
      · exact (f 1 (by decide)).symm.trans (f 0 (by decide)).symm
      exact ((f 0 (by decide)).trans ((f 1 (by decide)).trans (f 2 (by decide)))).symm
    exact n (by
      apply ext_getElem (by simp [l])
      intro t a b
      have u : t < 8 := by simp [l] at a;omega
      have e := (g t (by omega)).trans (g (2+t) (by omega)).symm
      simpa [getElem?_eq_getElem (show t < x.length by omega),
        getElem?_eq_getElem (show 2+t < x.length by omega)] using e)
  constructor
  · rw [windows,l]
    change [x.take 8,(x.drop 1).take 8,(x.drop 2).take 8].Nodup
    simp [n]
    constructor
    · simpa using aux 0 (by decide)
    simpa using aux 1 (by decide)
  intro q
  have g := uniform_at (d:=4) (.inr rfl) p
    (at_of_eq (x:=x) (z:=x) (a:=[]) (b:=[]) (by simp)) (by omega) (by decide)
    (constant6 q p (by omega))
  apply n
  apply ext_getElem?
  intro t
  by_cases lt : t < 8
  · rw [getElem?_take_of_lt lt,getElem?_take_of_lt lt,getElem?_drop]
    exact (g _ (by omega)).trans (g _ (by omega)).symm
  simp [getElem?_take,lt]

def real (I : Bag) (x : W) := (windows 7 x).filter (fun e => decide (e ∈ I))
def amount (d n : Nat) := if d=4 ∧ n=10 then 2 else n-7
def Tile (I : Bag) (x : W) := Sound x ∧
  ∀ d, Small d → Cycle d x → amount d x.length ≤ (real I x).length

structure State (I L : Bag) : Prop where
  clean : Clean 7 L
  covers : I ⊆ L.flatMap (windows 7)
  tiles : ∀ x ∈ L, Tile I x
  m : MaxAt 6 L

theorem tile_at8 (h : Tile I x) (l : x.length = 8) : x ∈ I := by
  obtain ⟨⟨_,_,d,t,p⟩,k⟩ := h
  have := k d t p
  have e : windows 7 x = [x] := by
    rw [windows,l]
    change [((x.drop 0).take 8)] = [x]
    simp [←l]
  simp [amount,l,real,e] at this
  by_cases b : x ∈ I
  · exact b
  simp [b] at this

theorem initial_state (nd : I.Nodup) (r : Ready I L) (reg : ∀ x ∈ I, Regular x) :
    State I L := by
  have n := r.1.2.nodup_iff.mp nd
  refine ⟨n,fun _ h => r.1.2.mem_iff.mp h,?_,r.2⟩
  intro w m
  have t := trail_of_mem r nd m
  have v : real I w = windows 7 w := filter_eq_self.mpr (fun _ i => decide_eq_true (t.2.2 i))
  refine ⟨⟨t.1,t.2.1,regular_trail t.1 (fun _ i => reg _ (t.2.2 i))⟩,?_⟩
  intro d _ _
  rw [v,size]
  unfold amount;split <;> omega
end Overlap.Stars.Passage
