import Overlap.Circuits
open List
namespace Overlap
variable {d t i j x k : Nat} {u v w : W}

theorem first_index (h : x ∉ u) : (u ++ x::v).idxOf x = u.length := by
  induction u with
  | nil => simp
  | cons y u ih =>
    simp at h
    simp [idxOf_cons,Ne.symm h.1,ih h.2]

theorem at_index (p : i ≤ u.length) (l : u.length ≤ k) :
    ((u++x::v).drop i).take (k+1) =
      u.drop i ++ x :: v.take (k-(u.length-i)) := by
  rw [drop_append_of_le_length p,take_append,take_of_length_le (by simp;omega : (u.drop i).length ≤ k+1),
    length_drop,show k+1-(u.length-i)=k-(u.length-i)+1 by omega,take_succ_cons]

theorem unique_mark (h : x ∉ u) (l : u.length ≤ k) (r : v.length = k) :
    (windows k (u++x::v)).Nodup ∧ ∀ w ∈ windows k (u++x::v), x ∈ w := by
  have s : (u++x::v).length - k = u.length+1 := by simp [r];omega
  unfold windows
  rw [s]
  constructor
  · unfold Nodup
    apply pairwise_map.mpr
    apply Pairwise.imp_of_mem _ nodup_range
    intro a b ma mb ne eq
    simp only [mem_range] at ma mb
    rw [at_index (by omega : a ≤ u.length) l,at_index (by omega : b ≤ u.length) l] at eq
    have m := congrArg (idxOf x) eq
    rw [first_index (fun a => h (mem_of_mem_drop a)),first_index (fun a => h (mem_of_mem_drop a)),
      length_drop,length_drop] at m
    omega
  intro w hw
  obtain ⟨a,ma,rfl⟩ := mem_map.mp hw
  rw [at_index (Nat.le_of_lt_succ (mem_range.mp ma)) l]
  simp

theorem has_two (h : w ∈ windows (K d t) (H d t ++ P d t i)) : 2 ∈ w := by
  obtain ⟨a,ma,rfl⟩ := mem_map.mp h
  have p := mem_range.mp ma
  simp at p
  unfold P
  rw [at_index (by simp;omega : a ≤ (H d t).length) (Nat.le_of_eq (lenH d t)),lenH,
      show K d t - (K d t - a) = a by omega]
  have g : 2 ∈ (H d t).take a ++ (H d t).drop a := by rw [take_append_drop];simp [H]
  rw [mem_append] at g
  simp [tag]; exact g.symm

theorem q_distinct :
    (windows (K d t) (B d t i ++ Q d t i)).Nodup ∧
      ∀ w ∈ windows (K d t) (B d t i ++ Q d t i), tag i ∈ w := by
  let F := Z t ++ R d
  let G := F.take (R d).length
  let I := F.drop (R d).length
  let V := F ++ tag i :: G
  have eq : G ++ I = F := take_append_drop ..
  have hv : V.length = K d t := by simp [V,F,G,K];omega
  have f : B d t i ++ (tag i :: G) = (R d ++ [tag i]) ++ V := by simp [B,V,Q,F]
  have g : V ++ I = Z t ++ B d t i := by simp [V,eq,B,Q];simp [F]
  have p : (windows (K d t) (B d t i ++ Q d t i)).Perm
      (windows (K d t) (F ++ tag i :: V)) := by
    have r := rotate (lenB ..) hv f g
    rw [append_assoc (B ..),cons_append,eq,show V ++ I = F ++ tag i :: F by simp [V,eq]] at r
    simp only [append_assoc,cons_append] at r
    exact r
  have a := unique_mark (x:=tag i) (u:=F) (by simp [F,Z,R,A,J,D,tag] <;> omega)
    (by simp [F,K];omega) hv
  exact ⟨p.nodup_iff.mpr a.1,fun w m => a.2 w (p.mem_iff.mp m)⟩

theorem block_info :
    Clean (K d t) (Pieces d t i) ∧
    ∀ w ∈ (Pieces d t i).flatMap (windows (K d t)), tag i ∈ w := by
  have p := unique_mark (x:=tag i) (u:=H d t) tagH (Nat.le_of_eq (lenH d t)) (lenH d t)
  have q := q_distinct (i:=i) (d:=d) (t:=t)
  have e := (toLeft (i:=i) (d:=d) (t:=t)).append (toRight (d:=d) (t:=t) (i:=i))
  unfold Clean
  simp only [Pieces,flatMap_cons,flatMap_nil,append_nil]
  constructor
  · apply e.nodup_iff.mp
    refine nodup_append.mpr ⟨p.1,q.1,?_⟩
    intro x mx y my eq
    subst y
    exact noTwo ((win_iff.mp (toRight.mem_iff.mp my)).2.subset (has_two mx))
  intro w m
  rcases mem_append.mp (e.mem_iff.mpr m) with h|h
  · exact p.2 _ h
  exact q.2 _ h

theorem clean_live {ids : List Nat} (h : ids.Nodup) : Clean (K d t) (Live d t ids) := by
  unfold Clean Live
  induction ids with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨hi,nd⟩ := nodup_cons.mp h
    rw [flatMap_cons,flatMap_append]
    refine nodup_append.mpr ⟨block_info.1,ih nd,?_⟩
    intro x mx y my eq
    subst y
    obtain ⟨w,mw,f⟩ := mem_flatMap.mp my
    have tagw := (win_iff.mp f).2.subset (block_info.2 x mx)
    obtain ⟨j,mj,g⟩ := mem_flatMap.mp mw
    simp only [Pieces,mem_cons,not_mem_nil,or_false] at g
    rcases g with rfl|rfl
    · exact hi ((tagLeft.mp tagw).symm ▸ mj)
    exact hi ((tagRight.mp tagw).symm ▸ mj)
end Overlap
