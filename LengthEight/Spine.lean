import LengthEight.FiveSites
open List
namespace Overlap.Stars.Exchange
open Cuts
variable {a m c d x r : Nat} {h y u b : W} {D : List Nat} {H L : Bag}

/-- Recover the three common letters and one of the two varying letters. -/
def readSite : W → Nat × Nat × Nat × Nat
  | [i,j,k,l,o,p,q] =>
    if i ≠ o then (j,k,l,i) else if j ≠ p then (k,l,i,j)
    else if k ≠ q then (l,i,j,k) else (i,j,k,l)
  | _ => (0,0,0,0)

theorem read_ok (ne : d ≠ x)
    (p : u ∈ windows 6 (Cuts.cut [a,m,c,d,a,m,c,x] 0)) :
    readSite u = (a,m,c,d) ∨ readSite u = (a,m,c,x) := by
  have e := places p
  simp only [mem_cons,not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readSite,ne,Ne.symm ne]

def Profile (a m c : Nat) (D : List Nat) (h : W) :=
  (∀ u ∈ windows 6 h, ∃ j ∈ D, readSite u = (a,m,c,j)) ∧
  (∀ b : W, b.length = 12 → Meets h b →
    ∃ k, Tagged a m c b k ∧ (k = none ∨ ∃ j ∈ D, k = some j))

theorem Profile.mono {E : List Nat} (p : Profile a m c D h) (e : D ⊆ E) : Profile a m c E h := by
  constructor
  · intro u i
    obtain ⟨j,z,t⟩ := p.1 _ i
    exact ⟨j,e z,t⟩
  intro b l s
  obtain ⟨k,t,m⟩ := p.2 _ l s
  refine ⟨k,t,?_⟩
  rcases m with z|⟨j,z,rfl⟩
  · exact .inl z
  exact .inr ⟨j,e z,rfl⟩

theorem describe (p : Pair4 h y) (nd : (windows 7 h).Nodup) :
    ∃ a m c d x, site a m c d ∈ windows 6 y ∧ Profile a m c [d,x] h := by
  obtain ⟨hl,yl,ch,cy,v,l,i,j⟩ := p
  obtain ⟨_,q⟩ := small (n:=4) cy yl (.inl rfl) (win_iff.mpr ⟨l,j⟩)
  obtain ⟨x,g,cov⟩ := big ch hl (win_iff.mpr ⟨l,i⟩)
  obtain ⟨a,m,c,d,rfl⟩ := four l q
  have ne := different (a:=a) (m:=m) (c:=c) (d:=d) (x:=x) nd g
  refine ⟨a,m,c,d,x,win_iff.mpr ⟨rfl,j⟩,?_,?_⟩
  · intro u t
    rcases read_ok ne (cov u t) with e|e
    · exact ⟨d,by simp,e⟩
    exact ⟨x,by simp,e⟩
  rintro b l ⟨_,cl,u,t,w,o⟩
  obtain ⟨k,e,v⟩ := by_site (a:=a) (m:=m) (c:=c) (d:=d) (x:=x) cl l
    (win_iff.mpr ⟨t,o⟩) (cov u (win_iff.mpr ⟨t,w⟩))
  refine ⟨k,e,?_⟩
  rcases v with rfl|rfl|rfl
  · exact .inl rfl
  · exact .inr ⟨d,by simp,rfl⟩
  exact .inr ⟨x,by simp,rfl⟩

inductive Spine (a m c : Nat) : List Nat → Bag → Prop where
  | nil : Spine a m c [] []
  | add {h y : W} {D : List Nat} {L : Bag} {d : Nat}
      (p : Pair4 h y) (s : site a m c d ∈ windows 6 y)
      (t : Spine a m c D L) : Spine a m c (d::D) (h::y::L)

theorem locate_four (p : Spine a m c D L) (e : d ∈ D) :
    ∃ y ∈ L, ClosedAt 7 y ∧ y.length = 11 ∧ site a m c d ∈ windows 6 y := by
  induction p with
  | nil => contradiction
  | add p s _ ih =>
    rcases mem_cons.mp e with rfl|o
    · exact ⟨_,mem_cons_of_mem _ (mem_cons_self ..),p.2.2.2.1,p.2.1,s⟩
    obtain ⟨y,k,t⟩ := ih o
    exact ⟨y,mem_cons_of_mem _ (mem_cons_of_mem _ k),t⟩

inductive Chain : Bag → Bag → Prop where
  | one {h y : W} (p : Pair4 h y) : Chain [h,y] [h]
  | add {h y z : W} {L H : Bag} (p : Pair4 h y) (t : Chain L H)
      (i : z ∈ H) (e : Meets h z) : Chain (h::y::L) (h::H)

theorem label_chain (p : Chain L H) (nd : Clean 7 L) :
    ∃ a m c D r, Spine a m c D L ∧ ∀ h ∈ H, Profile a m c (r::D) h := by
  induction p with
  | one t =>
    unfold Clean at nd
    rw [flatMap_cons,nodup_append] at nd
    obtain ⟨a,m,c,d,x,k,q⟩ := describe t nd.1
    refine ⟨a,m,c,[d],x,.add t k .nil,?_⟩
    intro h e
    obtain rfl := mem_singleton.mp e
    exact q.mono (by intro w; simp;exact Or.symm)
  | @add h y z L H t _ i meet ih =>
    unfold Clean at nd
    rw [flatMap_cons,nodup_append,flatMap_cons,nodup_append] at nd
    obtain ⟨a,m,c,D,r,k,q⟩ := ih nd.2.1.2.1
    obtain ⟨a',m',c',d,x,s,v⟩ := describe t nd.1
    obtain ⟨_,_,u,l,b,j⟩ := meet
    obtain ⟨f,g,e⟩ := v.1 u (win_iff.mpr ⟨l,b⟩)
    obtain ⟨w,o,t'⟩ := (q _ i).1 u (win_iff.mpr ⟨l,j⟩)
    simp only [e,Prod.mk.injEq] at t'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := t'
    have fresh : d ∉ D := by
      intro mem
      obtain ⟨w,mw,cl,len,siteW⟩ := locate_four k mem
      obtain ⟨u,i,j⟩ := shared_edge (p:=4) t.2.2.2.1 cl t.2.1 len (by decide)
        ((take_prefix 4 _).isInfix.trans (win_iff.mp s).2)
        ((take_prefix 4 _).isInfix.trans (win_iff.mp siteW).2) rfl
      exact nd.2.1.2.2 _ i _ (mem_flatMap.mpr ⟨_,mw,j⟩) rfl
    have root : ∃ j, r::D ⊆ j::d::D ∧ [d,x] ⊆ j::d::D := by
      rcases mem_cons.mp g with rfl|g
      · have z := (mem_cons.mp o).resolve_right fresh
        subst r
        exact ⟨x,by simp,by simp⟩
      obtain rfl := mem_singleton.mp g
      refine ⟨r,by simp,?_⟩
      intro u i
      simp at i ⊢
      rcases i with rfl|rfl
      · simp
      simp at o
      grind
    obtain ⟨j,v₁,v₂⟩ := root
    refine ⟨_,_,_,_,j,.add t s k,?_⟩
    intro b i
    rcases mem_cons.mp i with rfl|o
    · exact v.mono v₂
    exact (q _ o).mono v₁
end Overlap.Stars.Exchange
