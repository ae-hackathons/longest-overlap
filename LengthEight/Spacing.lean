import LengthEight.Contacts
open List
namespace Overlap.Stars
variable {x y h : W} {p i j d : Nat}

theorem shiftBack (c : ClosedAt 7 x) (l : x.length = p+7) (pos : 0 < p) (hi : i ≤ 7) :
    ∃ u, u < p ∧ ∀ t, t < p → x[u+t]? = x[i+t]? := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases m : i < p
    · exact ⟨i,m,fun _ _ => rfl⟩
    obtain ⟨u,b,e⟩ := ih (i-p) (by omega) (by omega)
    refine ⟨u,b,?_⟩
    intro t v
    rw [e t v,show i+t = p+(i-p+t) by omega,step c l (by omega)]

theorem edge {u v : Nat} (a : ClosedAt 7 x) (b : ClosedAt 7 y)
    (l : x.length = p+7) (m : y.length = p+7) (pos : 0 < p)
    (k : u < p) (r : v < p) (f : ∀ t, t < p → x[u+t]? = y[v+t]?) :
    ∃ e, e ∈ windows 7 x ∧ e ∈ windows 7 y := by
  have g : ∀ t, t < 8 → x[u+t]? = y[v+t]? := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      by_cases o : t < p
      · exact f _ o
      rw [show u+t=p+(u+(t-p)) by omega,show v+t=p+(v+(t-p)) by omega,
        step a l (by omega),step b m (by omega),ih _ (by omega) (by omega)]
  have eq : (x.drop u).take 8 = (y.drop v).take 8 := by
    apply ext_getElem?
    intro t
    rw [getElem?_take,getElem?_take,getElem?_drop,getElem?_drop]
    split
    next e => exact g _ e
    rfl
  refine ⟨_,win_iff.mpr ⟨show ((x.drop u).take 8).length = 8 by simp;omega,
    infix_iff_prefix_suffix.mpr ⟨_,take_prefix ..,drop_suffix ..⟩⟩,?_⟩
  rw [eq]
  exact win_iff.mpr ⟨by simp;omega,infix_iff_prefix_suffix.mpr ⟨_,take_prefix ..,drop_suffix ..⟩⟩

theorem spaced (cx : ClosedAt 7 x) (cy : ClosedAt 7 y)
    (lx : x.length = p+7) (ly : y.length = p+7)
    (pos : 0 < p) (s : Spot h x i) (t : Spot h y (i+d))
    (dis : ∀ e ∈ windows 7 x, e ∉ windows 7 y) :
    7 < d+p := by
  apply Nat.lt_of_not_ge
  intro hd
  obtain ⟨u,lu,f⟩ := leftAlign cx lx pos s
  obtain ⟨v,lv,g⟩ := leftAlign cy ly pos t
  obtain ⟨z,lz,k⟩ := shiftBack (i:=u+d) cx lx pos (by omega)
  have eq : ∀ a, a < p → x[z+a]? = y[v+a]? := by
    intro a ha
    rw [k a ha,Nat.add_assoc,f _ (by omega),g _ (by omega),Nat.add_assoc]
  obtain ⟨e,m,n⟩ := edge cx cy lx ly pos lz lv eq
  exact dis _ m n
end Overlap.Stars
