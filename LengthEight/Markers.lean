import LengthEight.Interleaving
open List
namespace Overlap
variable {a b : Account} {T : List Account} {x y w : W} {L : Bag}

def free (a : Account) : Bool := decide (a.word.length = 13 ∧ a.cost = 0)
def mark (a : Account) := a.word[6]?.getD 0
def zone (a : Account) : W :=
  (a.word.drop (7-a.r)).take (a.word.length+a.cost-14)

theorem marker (h : ClosedAt 7 a.word) (f : free a) :
    [mark a] <+: a.word ∧ [mark a] <:+ a.word := by
  simp only [free,decide_eq_true_eq] at f
  obtain ⟨z,l,⟨p,hp⟩,⟨q,hq⟩⟩ := h
  have u := congrArg length hq
  rw [length_append,l,f.1] at u
  have h6 : q.length = 6 := by omega
  have e : a.word[6]? = z[0]? := by
    rw [←hq,getElem?_append_right (by omega : q.length ≤ 6),h6]
  have g : a.word[6]? = z[6]? := by
    rw [←hp,getElem?_append_left (by omega : 6 < z.length)]
  constructor
  · apply IsPrefix.trans _ (show z <+: a.word from ⟨p,hp⟩)
    unfold mark
    rw [e]
    cases z with
    | nil => contradiction
    | cons b z => exact ⟨z,rfl⟩
  · apply IsSuffix.trans _ (show z <:+ a.word from ⟨q,hq⟩)
    unfold mark
    rw [g]
    refine ⟨z.take 6,?_⟩
    have eq : z.drop 6 = [z[6]?.getD 0] := by
      have m : (z.drop 6).length = 1 := by simp [l]
      have n : (z.drop 6)[0]? = z[6]? := by simp
      generalize z.drop 6 = v at m n ⊢
      cases v with
      | nil => contradiction
      | cons x v =>
        simp at m
        subst v
        rw [←n];rfl
    rw [←eq,take_append_drop]

theorem distinct (ha : ClosedAt 7 a.word) (hb : ClosedAt 7 b.word)
    (fa : free a) (fb : free b) (s : Safe a b) : mark a ≠ mark b := by
  intro eq
  have e := (marker ha fa).2
  rw [eq] at e
  have l := s.1 _ e (marker hb fb).1
  have f1 : a.cost = 0 := (of_decide_eq_true fa).2
  have f2 : b.cost = 0 := (of_decide_eq_true fb).2
  unfold Account.cost at f1 f2
  simp only [length_singleton,cap] at l
  omega

theorem in_zone (f : free a) (m : Meets a.word b.word) (s : Safe a b) :
    mark a ∈ zone b := by
  obtain ⟨ha,hb,u,l,⟨p,q,e⟩,⟨v,z,g⟩⟩ := m
  have len : a.word.length = 13 := (of_decide_eq_true f).1
  have co : a.cost = 0 := (of_decide_eq_true f).2
  unfold Account.cost at co
  have al : a.l = 0 := by omega
  have ar : a.r = 0 := by omega
  have i := s.1
  have j := s.2
  simp [cap,al,ar] at i j
  rw [←e] at ha i j
  rw [←g] at hb i j
  have h := through ha hb l i
  have k := through hb ha l j
  have r := congrArg length e
  have t := congrArg length g
  simp only [length_append,l] at r t
  let pos := v.length+q.length
  have mid : a.word[6]? = b.word[pos]? := by
    rw [←e,←g,getElem?_append_left (by simp;omega : 6 < (p++u).length),
      getElem?_append_left (by simp;unfold pos;omega : pos < (v++u).length),
      getElem?_append_right (by omega : p.length ≤ 6),
      getElem?_append_right (by unfold pos;omega : v.length ≤ pos),
      show 6-p.length = pos-v.length by unfold pos;omega]
  have pl : pos < b.word.length := by unfold pos;omega
  let d := pos - (7-b.r)
  have idx : d < (zone b).length := by
    simp only [zone,length_take,length_drop,Account.cost]
    unfold d pos;omega
  refine mem_iff_getElem.mpr ⟨d,idx,?_⟩
  unfold mark
  rw [mid,getElem?_eq_getElem pl]
  simp only [zone,getElem_take,getElem_drop,Option.getD_some]
  congr 1
  unfold d pos;omega
theorem safe_of_mem (s : T.Pairwise Safe) (i : a ∈ T) (j : b ∈ T)
    (neq : a.word ≠ b.word) : Safe a b := by
  induction T with
  | nil => contradiction
  | cons z T ih =>
    obtain ⟨f,t⟩ := pairwise_cons.mp s
    rcases mem_cons.mp i with rfl|i'
    · rcases mem_cons.mp j with rfl|j'
      · exact (neq rfl).elim
      exact f b j'
    rcases mem_cons.mp j with rfl|j'
    · exact (f a i').symm
    exact ih t i' j'

/-- Six steps or more per piece. Only six-step pieces must be on closed
    walks intersecting another closed walk. The partners need not be distinct. -/
def Six (L : Bag) := ∀ x ∈ L, 13 ≤ x.length ∧
  (x.length = 13 → ∃ y ∈ L, x ≠ y ∧ Meets x y)

theorem mark_count {L R : W} (nd : L.Nodup) (sub : L ⊆ R) :
    L.length ≤ R.length := by
  induction L generalizing R with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,n⟩ := nodup_cons.mp nd
    have m := sub (mem_cons_self ..)
    have aux : xs ⊆ R.erase x := by
      intro y hy
      have ne : y ≠ x := by rintro rfl;contradiction
      exact (mem_erase_of_ne ne).mpr (sub (mem_cons_of_mem _ hy))
    have q := ih n aux
    rw [length_erase_of_mem m] at q
    have pos := List.length_pos_of_mem m
    simp;omega

theorem located (e : T.map Account.word = L) (s : T.Pairwise Safe) (h : Six L) :
    (T.filter free).length ≤ (T.flatMap zone).length := by
  have nbr : ∀ a ∈ T.filter free, ∃ b ∈ T, Meets a.word b.word ∧ Safe a b := by
    intro a ha
    obtain ⟨i,j⟩ := mem_filter.mp ha
    have v : a.word ∈ L := e ▸ mem_map_of_mem i
    obtain ⟨y,m,n,g⟩ := (h _ v).2 (of_decide_eq_true j).1
    rw [←e] at m
    obtain ⟨b,k,rfl⟩ := mem_map.mp m
    exact ⟨b,k,g,safe_of_mem s i k n⟩
  have cl : ∀ a ∈ T.filter free, ClosedAt 7 a.word := by
    intro a ha
    obtain ⟨_,_,m,_⟩ := nbr _ ha
    exact m.1
  have nd : ((T.filter free).map mark).Nodup := by
    apply pairwise_map.mpr
    apply Pairwise.imp_of_mem _ (s.filter free)
    intro a b ha hb f
    exact distinct (cl a ha) (cl b hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2 f
  have inc : (T.filter free).map mark ⊆ T.flatMap zone := by
    intro u m
    obtain ⟨a,i,rfl⟩ := mem_map.mp m
    obtain ⟨b,j,g,f⟩ := nbr _ i
    exact mem_flatMap.mpr ⟨b,j,in_zone (mem_filter.mp i).2 g f⟩
  have u := mark_count nd inc
  rwa [length_map] at u

theorem capacity (h : ∀ a ∈ T, 13 ≤ a.word.length) :
    (T.flatMap zone).length + 14*T.length ≤
    (T.filter free).length + letters T + total Account.cost T ∧ 13*T.length ≤ letters T := by
  induction T with
  | nil => simp [letters,total]
  | cons a T ih =>
    have g := ih (fun b m => h b (mem_cons_of_mem _ m))
    have u := h a (mem_cons_self ..)
    have z : (zone a).length ≤ a.word.length + a.cost - 14 := by
      simp only [zone,length_take]
      omega
    simp only [flatMap_cons,length_append,length_cons,letters,total,map_cons,sum_cons,filter_cons] at g ⊢
    split
    · rw [length_cons];omega
    next e =>
      have k : ¬ (a.word.length = 13 ∧ a.cost = 0) :=
        fun p => e (decide_eq_true p)
      omega

theorem six_bound (p : Six L) (run : Run L [w]) :
    12*w.length + 175*L.length ≤ 25*(L.map length).sum := by
  obtain ⟨T,e,s,c⟩ := ledger run
  have i := letters_eq e
  have j : T.length = L.length := by rw [←e,length_map]
  have u := located e s p
  have v := capacity (T:=T) (fun a m => (p a.word (e ▸ mem_map_of_mem m)).1)
  unfold letters at v i
  omega

theorem six_ceiling (p : Six L) (run : Run L [w]) :
    12*w.length ≤ 25*(L.flatMap (windows 7)).length := by
  have := six_bound p run
  have := window_sum (L:=L) (fun a m => Nat.le_trans (by decide) (p a m).1)
  omega
end Overlap
