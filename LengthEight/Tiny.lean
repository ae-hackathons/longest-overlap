import LengthEight.Round
open List
namespace Overlap.Stars
variable {x y h : W} {p q i j n d : Nat}

def Share (x y : W) (n : Nat) := ∃ u v, u+n ≤ x.length ∧ v+n ≤ y.length ∧
  ∀ t, t < n → x[u+t]? = y[v+t]?

theorem Share.symm (s : Share x y n) : Share y x n := by
  obtain ⟨u,v,a,b,k⟩ := s
  exact ⟨v,u,b,a,fun t ht => (k t ht).symm⟩

theorem common (a : Spot h x i) (b : Spot h y (i+d)) (hd : n+d ≤ 7) :
    Share x y n := by
  obtain ⟨_,u,l,f⟩ := a
  obtain ⟨_,v,m,g⟩ := b
  refine ⟨u+d,v,by omega,by omega,?_⟩
  intro t ht
  rw [Nat.add_assoc,f _ (by omega),g _ (by omega),Nat.add_assoc]

theorem normalize (c : ClosedAt 7 x) (l : x.length=p+7) (pos : 0 < p) (hi : i+n ≤ x.length) :
    ∃ u, u < p ∧ ∀ t, t < n → x[u+t]? = x[i+t]? := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases m : i < p
    · exact ⟨i,m,fun _ _ => rfl⟩
    obtain ⟨u,b,e⟩ := ih (i-p) (by omega) (by omega)
    refine ⟨u,b,?_⟩
    intro t v
    rw [e t v,show i+t = p+(i-p+t) by omega,step c l (by omega)]

theorem normal_pair (a : ClosedAt 7 x) (b : ClosedAt 7 y)
    (l : x.length = p+7) (m : y.length = q+7) (k : 0 < p) (r : 0 < q)
    (s : Share x y n) :
    ∃ u v, u < p ∧ v < q ∧ ∀ t, t < n → x[u+t]? = y[v+t]? := by
  obtain ⟨i,j,g,h,f⟩ := s
  obtain ⟨u,w,e⟩ := normalize a l k g
  obtain ⟨v,z,d⟩ := normalize b m r h
  exact ⟨u,v,w,z,fun t ht => by rw [e t ht,d t ht,f t ht]⟩

theorem run_step (a : ClosedAt 7 x) (l : x.length = p+7) (v : i < p)
    {t : Nat} (ht : t+p < 8) : x[i+(t+p)]? = x[i+t]? := by
  rw [show i+(t+p) = p+(i+t) by omega,step a l (by omega)]

theorem repeated (a : ClosedAt 7 x) (l : x.length = p+7) (v : i < p)
    {t : Nat} (ht : t+p*n < 8) : x[i+(t+p*n)]? = x[i+t]? := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc t] at ht ⊢
    rw [run_step a l v ht,ih (by omega)]

def CommonEdge (x y : W) := ∃ e, e ∈ windows 7 x ∧ e ∈ windows 7 y

theorem same_edge (l : i+8 ≤ x.length) (m : j+8 ≤ y.length)
    (f : ∀ t, t < 8 → x[i+t]? = y[j+t]?) : CommonEdge x y := by
  have eq : (x.drop i).take 8 = (y.drop j).take 8 := by
    apply ext_getElem?
    intro t
    rw [getElem?_take,getElem?_take,getElem?_drop,getElem?_drop]
    split
    next e => exact f _ e
    rfl
  refine ⟨_,win_iff.mpr ⟨show ((x.drop i).take 8).length = 8 by simp;omega,
    infix_iff_prefix_suffix.mpr ⟨_,take_prefix ..,drop_suffix ..⟩⟩,?_⟩
  rw [eq]
  exact win_iff.mpr ⟨by simp;omega,infix_iff_prefix_suffix.mpr ⟨_,take_prefix ..,drop_suffix ..⟩⟩

theorem divides (a : ClosedAt 7 x) (b : ClosedAt 7 y)
    (l : x.length = p+7) (m : y.length = q+7) (k : 0 < p) (r : 0 < q)
    (dv : p ∣ q) (s : Share x y q) : CommonEdge x y := by
  obtain ⟨u,v,g,h,f⟩ := normal_pair a b l m k r s
  apply same_edge (i:=u) (j:=v) (by omega) (by omega)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases o : t < q
    · exact f _ o
    have z := ih (t-q) (by omega) (by omega)
    obtain ⟨n,e⟩ := dv
    have rep := repeated (n:=n) (t:=t-q) a l g (by omega)
    have rep' := run_step (t:=t-q) b m h (by omega)
    rw [e.symm,Nat.sub_add_cancel (by omega : q ≤ t)] at rep
    rw [Nat.sub_add_cancel (by omega : q ≤ t)] at rep'
    rw [rep,rep',z]

theorem two_three (a : ClosedAt 7 x) (b : ClosedAt 7 y)
    (l : x.length = 2+7) (m : y.length = 3+7)
    (s : Share x y 4) : CommonEdge x y := by
  obtain ⟨u,v,g,h,f⟩ := normal_pair a b l m (by decide) (by decide) s
  have x1 := run_step (t:=1) a l g (by decide)
  have y0 := run_step (t:=0) b m h (by decide)
  have link : x[u+1]? = x[u+0]? := by
    rw [←x1,f 3 (by decide),f 0 (by decide),y0]
  have X : ∀ t, t < 8 → x[u+t]? = x[u+0]? := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro ht
      by_cases o : t < 2
      · rcases (show t=0 ∨ t=1 by omega) with rfl|rfl
        · rfl
        exact link
      have z := run_step (t:=t-2) a l g (by omega)
      rw [Nat.sub_add_cancel (by omega : 2 ≤ t)] at z
      rw [z,ih _ (by omega) (by omega)]
  apply same_edge (i:=u) (j:=v) (by omega) (by omega)
  intro t
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro ht
    by_cases e : t < 4
    · exact f _ e
    have z := run_step (t:=t-3) b m h (by omega)
    rw [Nat.sub_add_cancel (by omega : 3 ≤ t)] at z
    rw [z,←ih _ (by omega) (by omega),X _ ht,X (t-3) (by omega)]
end Overlap.Stars
