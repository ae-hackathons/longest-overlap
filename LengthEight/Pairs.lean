import LengthEight.Joint
open List
namespace Overlap.Stars.Passage
variable {L I : Bag} {n : Nat} {x y k g opt : W}
set_option maxHeartbeats 500000

def key5 (x : W) := decode (x.take 5)

theorem color_edge (t : Color y k) (u : x ∈ windows 7 y) :
    key5 x = k ∧ Color x (key5 x) := by
  obtain ⟨l,o⟩ := win_iff.mp u
  have i : key5 x = k := t _ (win_iff.mpr ⟨by simp [l],(take_prefix ..).isInfix.trans o⟩)
  refine ⟨i,?_⟩
  rw [i]
  intro w e
  exact t w (win_iff.mpr ⟨(win_iff.mp e).1,(win_iff.mp e).2.trans o⟩)

theorem color_bound (a : Color x (key5 x)) (b : Color y (key5 y)) (ne : key5 x ≠ key5 y) :
    Bound 4 x y := by
  intro v s p
  apply Nat.le_of_not_gt
  intro h
  have l : (v.take 5).length = 5 := by simp;omega
  have i := (take_prefix 5 v).isInfix
  exact ne ((a _ (win_iff.mpr ⟨l,i.trans s.isInfix⟩)).symm.trans
    (b _ (win_iff.mpr ⟨l,i.trans p.isInfix⟩)))

inductive Pairs : Bag → Nat → Prop where
  | nil : Pairs [] 0
  | add {h y : W} {L : Bag} {n : Nat} (p : Joint h y) (t : Pairs L n) :
      Pairs (h::y::L) (n+1)
  | perm {L M : Bag} {n : Nat} (p : L.Perm M) (t : Pairs L n) : Pairs M n

theorem colors (p : Pairs L n) (nd : Clean 7 L) :
    (∀ w ∈ L, ∃ k, Color w k) ∧
    ∃ K : Bag, K.Nodup ∧ K.length = n ∧
      ∀ k ∈ K, ∃ y ∈ L, y.length = 12 ∧ Color y k ∧ mark k ∈ windows 7 y := by
  induction p with
  | nil => exact ⟨by simp,[],by simp⟩
  | perm q _ ih =>
    obtain ⟨i,K,e,l,j⟩ := ih ((q.flatMap_right (windows 7)).nodup_iff.mpr nd)
    refine ⟨fun w m => i w (q.mem_iff.mpr m),K,e,l,?_⟩
    intro k u
    obtain ⟨w,m,o⟩ := j k u
    exact ⟨w,q.mem_iff.mp m,o⟩
  | @add h y L n a _ ih =>
    change Clean 7 ([h,y]++L) at nd
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨i,K,e,l,j⟩ := ih nd.2.1
    obtain ⟨k,t,s⟩ := (shape a).1
    have no : k ∉ K := by
      intro f
      obtain ⟨w,m,_,_,g⟩ := j k f
      exact nd.2.2 _ (mem_flatMap.mpr ⟨y,by simp,s⟩) _ (mem_flatMap.mpr ⟨w,m,g⟩) rfl
    refine ⟨?_,k::K,nodup_cons.mpr ⟨no,e⟩,by simp [l],?_⟩
    · intro w m
      rcases mem_append.mp (show w ∈ [h,y]++L from m) with m|m
      · exact ⟨k,t _ m⟩
      exact i w m
    intro u m
    rcases mem_cons.mp m with rfl|m
    · exact ⟨y,by simp,a.2.2.1,t y (by simp),s⟩
    obtain ⟨w,m,v⟩ := j _ m
    exact ⟨w,by simp [m],v⟩

theorem pairs_cost {T : List Account} (p : Pairs L n)
    (e : T.map Account.word = L) (u : T.Pairwise Safe) : Paid T (59*n) := by
  induction p generalizing T with
  | nil =>
    simp at e
    simp [Paid,e]
  | perm p _ ih =>
    obtain ⟨A,f,q⟩ := perm_lift (T:=T) (p.trans (by rw [e]))
    exact (ih f ((q.pairwise_iff Safe.symm).mpr u)).perm q
  | @add h y L n a _ ih =>
    match T with
    | [] | [_] => simp at e
    | x::z::T =>
      simp only [map_cons,cons.injEq] at e
      obtain ⟨s,t⟩ := pairwise_cons.mp u
      have f := (shape a).2 x z e.1 e.2.1 (s z (mem_cons_self ..))
      rw [show 59*(n+1) = 59+59*n by omega]
      exact f.append (ih e.2.2 (pairwise_cons.mp t).2)

theorem pairs_bound (p : Pairs L n) (d : Decomp I L) (nd : I.Nodup)
    (cover : Covers I opt) (run : Run L [g]) : 12*g.length + 16*n ≤ 25*opt.length := by
  obtain ⟨i,K,e,l,j⟩ := colors p (d.2.nodup_iff.mp nd)
  let code := fun k : W => K.idxOf k
  let tag := code ∘ key5
  have nodup : (K.map code).Nodup := by
    apply pairwise_map.mpr
    apply Pairwise.imp_of_mem _ e
    intro x y a b ne h
    have q : K[code x]? = some x := by
      rw [getElem?_eq_getElem (idxOf_lt_length_iff.mpr a),getElem_idxOf]
    have t : K[code y]? = some y := by
      rw [getElem?_eq_getElem (idxOf_lt_length_iff.mpr b),getElem_idxOf]
    rw [h,t] at q
    exact ne (Option.some.inj q.symm)
  have sub : K.map code ⊆ I.map tag := by
    intro u o
    obtain ⟨k,z,rfl⟩ := mem_map.mp o
    obtain ⟨y,m,s,t,_⟩ := j k z
    obtain ⟨w,v⟩ := length_pos_iff_exists_mem.mp (show 0 < (windows 7 y).length by simp [s])
    exact mem_map.mpr ⟨w,d.2.mem_iff.mpr (mem_flatMap.mpr ⟨_,m,v⟩),by
      simp [tag,(color_edge t v).1]⟩
  have info : ∀ w ∈ I, w.length = 8 ∧ Color w (key5 w) := by
    intro w m
    obtain ⟨y,z,v⟩ := mem_flatMap.mp (d.2.mem_iff.mp m)
    obtain ⟨k,t⟩ := i y z
    exact ⟨(win_iff.mp v).1,(color_edge t v).2⟩
  let F := fun t : Nat => if t ≤ 3 then tag else fun _ : W => 0
  let C := fun t : Nat => if t ≤ 3 then K.map code else []
  have b : Present I F C := by
    intro t _ _
    by_cases h : t ≤ 3
    · simpa [C,F,h] using And.intro nodup sub
    simp [C,F,h]
  have r : Respects I F := by
    intro t lo hi x m y v h
    by_cases q : t ≤ 3
    · simp only [F,ite_eq_left q] at h
      have k := color_bound (info _ m).2 (info _ v).2 (fun e => h (congrArg code e))
      exact fun w s z => Nat.le_trans (k w s z) (by omega)
    simp [F,q] at h
  have z : levels C 7 = 3*n := by simp [levels,C,l];omega
  have := multilevel nd (fun w m => (info w m).1) r b cover
  obtain ⟨T,te,ts,tv⟩ := ledger run
  have k := pairs_cost p te ts
  have eu := letters_eq te
  have w := window_sum (L:=L) (fun w m => Nat.le_of_lt (d.1 _ m))
  rw [←d.2.length_eq] at w
  have len : T.length = L.length := by rw [←te,length_map]
  unfold Paid at k
  unfold letters at k eu
  omega
end Overlap.Stars.Passage
