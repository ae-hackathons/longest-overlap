import Overlap.Bounds
open List
namespace Overlap
variable {d t : Nat} {ids prev : List Nat}

theorem max_bad (h : ids.Nodup) (r : Nat) : MaxAt r (ids.map (Bad d t)) := by
  unfold MaxAt
  induction ids with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨hi,nd⟩ := nodup_cons.mp h
    refine pairwise_cons.mpr ⟨?_,ih nd⟩
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    exact badPair (i:=i) (j:=j) (fun e => hi (e.symm ▸ hj))

theorem max_live (h : (ids++prev).Nodup) :
    MaxAt (d+1) (ids.flatMap (Pieces d t) ++ prev.map (Bad d t)) := by
  induction ids with
  | nil => exact max_bad h _
  | cons i ids ih =>
    obtain ⟨hi,nd⟩ := nodup_cons.mp h
    have bounds : ∀ w ∈ ids.flatMap (Pieces d t) ++ prev.map (Bad d t),
        Both (d+1) (Left d t i) w ∧ Both (d+1) (Right d t i) w := by
      intro w hw
      rcases mem_append.mp hw with m|m
      · obtain ⟨j,hj,f⟩ := mem_flatMap.mp m
        have ne : i ≠ j := fun e => hi (mem_append_left _ (e.symm ▸ hj))
        simp only [Pieces,mem_cons,not_mem_nil,or_false] at f
        rcases f with rfl|rfl
        · exact ⟨leftPair ne,⟨(leftRight ne.symm).2,(leftRight ne.symm).1⟩⟩
        · exact ⟨leftRight ne,rightPair ne⟩
      · obtain ⟨j,hj,rfl⟩ := mem_map.mp m
        have ne : i ≠ j := fun e => hi (mem_append_right _ (e.symm ▸ hj))
        exact ⟨leftBad ne,rightBad ne⟩
    simp only [flatMap_cons,Pieces,cons_append,nil_append]
    refine pairwise_cons.mpr ⟨?_,pairwise_cons.mpr ⟨fun w m => (bounds w m).2,ih nd⟩⟩
    intro w m
    rcases mem_cons.mp m with rfl|m
    · exact ⟨LtoR,RtoL⟩
    exact (bounds w m).1

theorem play (h : (ids++prev).Nodup) :
    Run (ids.flatMap (Pieces d t) ++ prev.map (Bad d t)) ((ids++prev).map (Bad d t)) := by
  induction ids generalizing prev with
  | nil => exact .reorder (Perm.refl _)
  | cons i ids ih =>
    have m := max_live (d:=d) (t:=t) h
    simp only [flatMap_cons,Pieces,cons_append,nil_append] at m ⊢
    have g := Run.join (D d ++ P d t i ++ Q d t i ++ [2,1]) (J d) (Tail d t i)
      (ids.flatMap (Pieces d t) ++ prev.map (Bad d t))
    rw [←left_eq,←right_eq,lenJ] at g
    have p : (ids ++ i::prev).Perm ((i::ids)++prev) := perm_middle
    have f := ih (p.nodup_iff.mpr h)
    rw [map_cons] at f
    exact .trans (g m) (.trans (.reorder perm_middle.symm) (.trans f (.reorder (p.map _))))

-- At the last stage, distinct strings end in letters absent from each other.
def Apart (u v : W) := ∃ x, [x] <:+ u ∧ x ∉ v
def Separated (L : Bag) := L.Pairwise (fun u v => Apart u v ∧ Apart v u)

theorem separated_max {L : Bag} (s : Separated L) : MaxAt 0 L := by
  apply Pairwise.imp _ s
  rintro _ _ ⟨⟨_,a,b⟩,⟨_,c,e⟩⟩
  exact ⟨end_free a b,end_free c e⟩

theorem finish {L : Bag} (s : Separated L) (ne : L ≠ []) : Run L [L.flatten] := by
  match L with
  | [] => contradiction
  | [a] => simp;exact .reorder (Perm.refl _)
  | a::b::l =>
    have g := Run.join a [] b l
    simp only [length_nil,append_nil,nil_append] at g
    have s' : Separated ((a++b)::l) := by
      obtain ⟨ha,hb⟩ := pairwise_cons.mp s
      obtain ⟨hb,hl⟩ := pairwise_cons.mp hb
      refine pairwise_cons.mpr ⟨?_,hl⟩
      intro w m
      obtain ⟨⟨x,hx,nx⟩,⟨y,hy,ny⟩⟩ := hb w m
      obtain ⟨z,hz,nz⟩ := (ha w (mem_cons_of_mem _ m)).2
      have eq : [y] = [z] := by
        rcases suffix_or_suffix_of_suffix hy hz with e|e
        · exact e.eq_of_length rfl
        exact (e.eq_of_length rfl).symm
      have := (cons.inj eq).1
      subst z
      exact ⟨⟨x,hx.trans (suffix_append _ _),nx⟩,⟨y,hy,by simp [nz,ny]⟩⟩
    have f := finish s' (by simp)
    simp only [flatten_cons,append_assoc] at f ⊢
    exact .trans (g (separated_max s)) f
termination_by L.length
decreasing_by simp

theorem sep_bad (h : ids.Nodup) : Separated (ids.map (Bad d t)) := by
  unfold Separated
  induction ids with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨hi,nd⟩ := nodup_cons.mp h
    refine pairwise_cons.mpr ⟨?_,ih nd⟩
    intro w hw
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hw
    have e : i ≠ j := fun e => hi (e.symm ▸ hj)
    exact ⟨⟨tag i,endB,fun m => e (tagBad.mp m)⟩,⟨tag j,endB,fun m => e (tagBad.mp m).symm⟩⟩
end Overlap
