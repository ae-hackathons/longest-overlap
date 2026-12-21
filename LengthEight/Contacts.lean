import LengthEight.Structure8
open List
namespace Overlap.Stars
variable {x y h : W} {p q i j d : Nat} {a b : Account}

/-- The length-seven vertex at position i on the host also occurs on x. -/
def Spot (h x : W) (i : Nat) := i+7 ≤ h.length ∧
  ∃ j, j+7 ≤ x.length ∧ ∀ t, t < 7 → x[j+t]? = h[i+t]?

theorem locate (m : Meets x h) : ∃ i, Spot h x i := by
  obtain ⟨_,_,u,l,⟨r,s,e⟩,⟨v,w,f⟩⟩ := m
  subst h x
  refine ⟨v.length,by simp [l],r.length,by simp [l],?_⟩
  intro t ht
  simp only [append_assoc,getElem?_append_right (by omega : r.length ≤ r.length+t),
    getElem?_append_right (by omega : v.length ≤ v.length+t),Nat.add_sub_cancel_left,
    getElem?_append_left (by omega : t < u.length)]

theorem step (c : ClosedAt 7 x) (l : x.length = p+7) {t : Nat} (ht : t < 7) :
    x[p+t]? = x[t]? := by
  obtain ⟨u,g,r,s⟩ := c
  rw [prefix_iff_eq_take,g] at r
  rw [suffix_iff_eq_drop,g,l,Nat.add_sub_cancel] at s
  rw [←getElem?_drop,←s,r,getElem?_take_of_lt ht]

theorem leftAlign (c : ClosedAt 7 x) (l : x.length = p+7) (pos : 0 < p)
    (s : Spot h x i) :
    ∃ u, u < p ∧ ∀ t, t < 7 → x[u+t]? = h[i+t]? := by
  obtain ⟨_,u,v,k⟩ := s
  by_cases e : u = p
  · subst u
    exact ⟨0,pos,fun t ht => by rw [Nat.zero_add,← step c l ht,k _ ht]⟩
  exact ⟨u,by omega,k⟩

theorem rightAlign (c : ClosedAt 7 x) (l : x.length = p+7) (pos : 0 < p)
    (s : Spot h x i) :
    ∃ u, 0 < u ∧ u ≤ p ∧ ∀ t, t < 7 → x[u+t]? = h[i+t]? := by
  obtain ⟨_,u,v,k⟩ := s
  by_cases e : u = 0
  · subst u
    exact ⟨p,pos,by omega,fun t ht => by rw [step c l ht];simpa using k _ ht⟩
  exact ⟨u,by omega,by omega,k⟩

theorem overlap {u v n r : Nat} (cx : ClosedAt 7 x) (cy : ClosedAt 7 y)
    (lx : x.length = p+7) (ly : y.length = q+7)
    (av : v ≤ q) (hu : 7 ≤ u+n)
    (eq : ∀ t, t < n → x[u+t]? = y[v+t]?) (bd : Bound r x y) :
    7 + v ≤ u + q + r := by
  by_cases e : u+q < 7+v
  · let k := 7+v-(u+q)
    have kl : k ≤ 7 := by unfold k;omega
    have w : x.drop (x.length-k) = y.take k := by
      apply ext_getElem?
      intro t
      by_cases ht : t < k
      · have f := eq (q-v+t) (by unfold k at *;omega)
        rw [show v+(q-v+t) = q+t by omega,step cy ly (by omega)] at f
        rw [getElem?_drop,getElem?_take_of_lt ht,show x.length-k+t = p+(u+(q-v+t)) by unfold k;omega,
          step cx lx (by unfold k at *;omega)]
        exact f
      rw [getElem?_eq_none (by rw [length_drop];omega),getElem?_eq_none (by rw [length_take];omega)]
    have z := bd (y.take k) (w ▸ (drop_suffix (x.length-k) x)) (take_prefix ..)
    rw [length_take] at z
    unfold k at *
    omega
  omega

theorem near (cx : ClosedAt 7 a.word) (cy : ClosedAt 7 b.word)
    (lx : a.word.length = p+7) (ly : b.word.length = q+7)
    (px : 0 < p) (py : 0 < q) (s : Spot h a.word i) (t : Spot h b.word (i+d))
    (hd : d ≤ 1) (safe : Safe a b) : 14 ≤ p+q+a.cost+b.cost := by
  obtain ⟨u,lu,f⟩ := leftAlign cx lx px s
  obtain ⟨v,lv,kv,g⟩ := rightAlign cy ly py t
  have eq : ∀ z, z < 7-d → a.word[u+d+z]? = b.word[v+z]? := by
    intro z hz
    rw [Nat.add_assoc,f _ (by omega),g _ (by omega),Nat.add_assoc]
  have a1 := overlap cx cy lx ly kv (by omega) eq safe.1
  have a2 := overlap cy cx ly lx (u:=v) (v:=u+d) (n:=7-d) (by omega) (by omega)
    (fun z m => (eq z m).symm) safe.2
  have := caps a b
  omega
end Overlap.Stars
