import LengthEight.SixShape
open List
namespace Overlap.Stars.Exchange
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

inductive Islands : Bag → Nat → Prop where
  | nil : Islands [] 0
  | add {h y b : W} {L : Bag} {n : Nat} (p : SixGroup h y b) (t : Islands L n) :
      Islands (h::y::b::L) (n+1)
  | perm {L M : Bag} {n : Nat} (p : L.Perm M) (t : Islands L n) : Islands M n

theorem colors (p : Islands L n) (nd : Clean 7 L) :
    (∀ w ∈ L, ∃ k, Color w k) ∧
    ∃ K : Bag, K.Nodup ∧ K.length = n ∧
      ∀ k ∈ K, ∃ y ∈ L, ClosedAt 7 y ∧ y.length = 11 ∧ Color y k ∧
        base4 k <:+: y ∧ (base4 k).length = 4 := by
  induction p with
  | nil => exact ⟨by simp,[],by simp⟩
  | perm q _ ih =>
    obtain ⟨i,K,e,l,j⟩ := ih ((q.flatMap_right (windows 7)).nodup_iff.mpr nd)
    refine ⟨fun w m => i w (q.mem_iff.mpr m),K,e,l,?_⟩
    intro k u
    obtain ⟨w,m,o⟩ := j k u
    exact ⟨w,q.mem_iff.mp m,o⟩
  | @add h y b L n a _ ih =>
    change Clean 7 ([h,y,b]++L) at nd
    unfold Clean at nd
    rw [flatMap_append,nodup_append] at nd
    obtain ⟨i,K,e,l,j⟩ := ih nd.2.1
    obtain ⟨k,t,s,o⟩ := shape6 a nd.1
    have cy := a.2.2.2.1.2.1
    have no : k ∉ K := by
      intro f
      obtain ⟨w,m,cl,r,_,g,_⟩ := j k f
      obtain ⟨u,v,z⟩ := shared_edge (p:=4) cy cl a.2.1 r (by decide) s g o
      exact nd.2.2 _ (mem_flatMap.mpr ⟨y,by simp,v⟩) _ (mem_flatMap.mpr ⟨w,m,z⟩) rfl
    refine ⟨?_,k::K,nodup_cons.mpr ⟨no,e⟩,by simp [l],?_⟩
    · intro w m
      rcases mem_append.mp (show w ∈ [h,y,b]++L from m) with m|m
      · exact ⟨k,t _ m⟩
      exact i w m
    intro u m
    rcases mem_cons.mp m with rfl|m
    · exact ⟨y,by simp,cy,a.2.1,t y (by simp),s,o⟩
    obtain ⟨w,m,v⟩ := j _ m
    exact ⟨w,by simp [m],v⟩

theorem islands_budget (p : Islands L n) : Budget L (57*(n : Int)) := by
  induction p with
  | nil =>
    apply raw
    intro T e
    simp at e
    simp [need,letters,total,e]
  | perm p _ ih => exact ih.perm p
  | @add h y b L n a _ ih =>
    obtain ⟨l,u,v,_⟩ := a
    exact ((solo h).append ((solo y).append ((solo b).append ih))).weaken (by omega)

theorem islands_bound (p : Islands L n) (d : Decomp I L) (nd : I.Nodup)
    (cover : Covers I opt) (run : Run L [g]) : 12*g.length + 18*n ≤ 25*opt.length := by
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
    obtain ⟨y,m,_,s,t,_⟩ := j k z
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
  have := (islands_budget p).result d run
  omega
end Overlap.Stars.Exchange
