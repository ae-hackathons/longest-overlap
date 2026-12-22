import LengthEight.Outcomes
open List
namespace Overlap.Stars.Passage
open Exchange
namespace Stress
variable {A : List Nat} {L : Bag} {i : Nat} {g opt : W}

def x (i : Nat) : W := [4*i,4*i+1,4*i+2,4*i+3,4*i,4*i+1,4*i+2,4*i+3]
def y (i : Nat) : W := [4*i+2,4*i+3,4*i,4*i+1,4*i+2,4*i+3,4*i,4*i+1]
def inputs (A : List Nat) : Bag := A.flatMap fun i => [x i,y i]
def slots (A : List Nat) : Slots := A.flatMap fun i => [(x i,y i),(y i,x i)]

theorem info (w : W) (m : w ∈ inputs A) :
    w.length=8 ∧ Regular w ∧ first w ≠ lastV w := by
  obtain ⟨i,_,t⟩ := mem_flatMap.mp m
  have r (a b c d : Nat) : Regular [a,b,c,d,a,b,c,d] := by
    refine ⟨4,.inr rfl,?_⟩
    have h : ∀ j ∈ range 8, [a,b,c,d,a,b,c,d][j]? = [a,b,c,d][j%4]? := by
      intro j v
      change j ∈ [0,1,2,3,4,5,6,7] at v
      simp only [mem_cons,not_mem_nil,or_false] at v
      rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    intro p q u v e
    rw [h _ (mem_range.mpr u),h _ (mem_range.mpr v),e]
  simp only [mem_cons,not_mem_nil,or_false] at t
  rcases t with rfl|rfl
  · refine ⟨rfl,r ..,?_⟩
    intro e
    have t := congrArg (fun z : W => z[0]?) e
    change some (4*i) = some (4*i+1) at t
    have := Option.some.inj t;omega
  refine ⟨rfl,r ..,?_⟩
  intro e
  have t := congrArg (fun z : W => z[0]?) e
  change some (4*i+2) = some (4*i+3) at t
  have := Option.some.inj t;omega

def tag (w : W) := (w[0]?).getD 0
def tags (A : List Nat) := ((inputs A).flatMap (windows 6)).map tag

theorem tag_cons (i : Nat) (A : List Nat) :
    tags (i::A) = (4*i)::(4*i+1)::(4*i+2)::(4*i+3)::tags A := rfl

theorem clean (nd : A.Nodup) : Clean 6 (inputs A) := by
  suffices (tags A).Nodup from Pairwise.imp (fun h e => h (congrArg tag e)) (pairwise_map.mp this)
  have q : ∀ B, ∀ j ∈ tags B, j/4 ∈ B := by
    intro B
    induction B with
    | nil => simp [tags,inputs]
    | cons a B ih =>
      intro j m
      rw [tag_cons] at m
      simp only [mem_cons] at m ⊢
      rcases m with rfl|rfl|rfl|rfl|m
      all_goals first | left;omega | exact .inr (ih _ m)
  induction A with
  | nil => simp [tags,inputs]
  | cons a A ih =>
    obtain ⟨n,h⟩ := nodup_cons.mp nd
    have k (j : Nat) (p : j/4=a) : j ∉ tags A := fun t => n (p ▸ q A _ t)
    rw [tag_cons]
    simp only [nodup_cons,mem_cons]
    have := k (4*a) (by omega)
    have := k (4*a+1) (by omega)
    have := k (4*a+2) (by omega)
    have := k (4*a+3) (by omega)
    have := ih h
    grind

theorem assign (A : List Nat) : Assignment (inputs A) (slots A) := by
  induction A with
  | nil => exact ⟨.refl _,.refl _⟩
  | cons i A ih =>
    exact ⟨(ih.1.cons _).cons _,((ih.2.cons _).cons _).trans (Perm.swap ..)⟩

theorem two (a : i ∈ A) : Link (inputs A) (x i) (y i) 6 ∧ Link (inputs A) (y i) (x i) 6 := by
  have p : x i ∈ inputs A := mem_flatMap.mpr ⟨_,a,by simp⟩
  have q : y i ∈ inputs A := mem_flatMap.mpr ⟨_,a,by simp⟩
  have t := (info _ p).2.2
  have u := (info _ q).2.2
  exact ⟨⟨p,t,q,u,(x i).drop 2,drop_suffix ..,⟨[4*i,4*i+1],rfl⟩,rfl,by decide⟩,
    ⟨q,u,p,t,(y i).drop 2,drop_suffix ..,⟨[4*i+2,4*i+3],rfl⟩,rfl,by decide⟩⟩

theorem gap (i : Nat) : shortage (x i) (y i) 6 = 18 ∧ shortage (y i) (x i) 6 = 18 := by
  have n : x i ≠ y i := by
    intro e
    have t : 4*i = 4*i+2 := congrArg tag e
    omega
  simp only [shortage,toll,rebate,ite_eq_right n,ite_eq_right (Ne.symm n)]
  simp [initialPrice,finalPrice,x,y]

theorem expense (r : Ready (inputs A) (inputs A)) :
    36*A.length ≤ score (demand (inputs A)) (slots A) := by
  suffices ∀ B : List Nat, B ⊆ A → 36*B.length ≤ score (demand (inputs A)) (slots B) from
    this A (fun _ i => i)
  intro B
  induction B with
  | nil => simp
  | cons i B ih =>
    intro s
    obtain ⟨p,q⟩ := two (s (mem_cons_self ..))
    have u := demand_ge r p
    have v := demand_ge r q
    rw [(gap _).1] at u
    rw [(gap _).2] at v
    specialize ih (fun _ t => s (mem_cons_of_mem _ t))
    simp only [score,slots,flatMap_cons,length_cons,cons_append,nil_append,map_cons,sum_cons] at ih ⊢
    omega

theorem expensive_safe (n : Nat) :
    let I := inputs (range n)
    Ready I I ∧ Budget (I.filter looped) 0 ∧
    (∃ P, Assignment I P ∧ 36*n ≤ score (demand I) P) ∧
    (∀ opt g, Covers I opt → Run I [g] → 12*g.length + 104 ≤ 25*opt.length) := by
  let I := inputs (range n)
  have u : ∀ w ∈ I, w.length = 8 := fun _ m => (info _ m).1
  have r : Ready I I := ⟨initial u,(clean nodup_range).maximal⟩
  refine ⟨r,no_closed (fun _ m => (info _ m).2.2),
    ⟨_,assign _,by simpa using expense r⟩,?_⟩
  intro opt g c t
  exact regular_bound (distinct r) u (fun _ m => (info _ m).2.1) c t

theorem capacity {tax offset : W → Nat} (h : Schedule (inputs A) tax offset) :
    36*A.length ≤ pay tax (inputs A) := by
  suffices ∀ B : List Nat, B ⊆ A → 36*B.length ≤ pay tax (inputs B) from
    this A (fun _ i => i)
  intro B
  induction B with
  | nil => simp
  | cons i B ih =>
    intro s
    obtain ⟨p,q⟩ := two (s (mem_cons_self ..))
    have u := h _ _ _ p
    have v := h _ _ _ q
    obtain ⟨m,n⟩ := gap i
    unfold shortage at m n
    specialize ih (fun _ t => s (mem_cons_of_mem _ t))
    simp only [pay,inputs,flatMap_cons,length_cons,cons_append,nil_append,map_cons,sum_cons] at ih ⊢
    omega

theorem method_limit (n : Nat) (l : 3 ≤ n) :
    let I := inputs (range n)
    (∀ tax offset, Schedule I tax offset → 103 < pay tax I) ∧
    (∃ P, Assignment I P ∧ 103 < score (demand I) P) ∧
    (∀ opt g, Covers I opt → Run I [g] → 12*g.length + 104 ≤ 25*opt.length) := by
  obtain ⟨_,_,⟨P,t,m⟩,b⟩ := expensive_safe n
  refine ⟨?_,⟨P,t,by omega⟩,b⟩
  intro tax offset s
  have := capacity s
  rw [length_range] at this
  omega
end Stress
end Overlap.Stars.Passage
