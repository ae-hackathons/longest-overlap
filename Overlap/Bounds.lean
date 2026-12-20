import Overlap.Words
open List
namespace Overlap
variable {d t i j : Nat} {u v w : W} {x : Nat}

theorem pre_limit (h : (u++[x]) <+: w) (p : v <+: w) (a : x ∉ v) : v <+: u := by
  rcases prefix_or_prefix_of_prefix p h with q|q
  · have l := q.length_le
    rw [length_append,length_singleton] at l
    by_cases g : v.length ≤ u.length
    · rw [prefix_iff_eq_take] at q ⊢
      rwa [take_append_of_le_length g] at q
    have := q.eq_of_length (by simp;omega)
    exact (a (by rw [this];simp)).elim
  exact (a (q.subset (by simp))).elim

theorem post_limit (h : (x::u) <:+ w) (p : v <:+ w) (a : x ∉ v) : v <:+ u := by
  rcases suffix_or_suffix_of_suffix p h with q|q
  · obtain ⟨r,e⟩ := q
    cases r with
    | nil => simp at e;exact (a (by rw [e];simp)).elim
    | cons z zs => exact ⟨zs,(cons.inj e).2⟩
  exact (a (q.subset (by simp))).elim

theorem end_free (s : [x] <:+ u) (a : x ∉ w) : Bound 0 u w := by
  intro v l r
  exact (post_limit (u:=[]) s l (fun h => a (r.subset h))).length_le

theorem beginL : D d ++ [tag i] <+: Left d t i := by
  exact ⟨Z t ++ R d ++ [2] ++ R d ++ Q d t i ++ [2] ++ A d, by simp [Left,P,H]⟩
theorem endR : [tag i] <:+ Right d t i := suffix_append _ _
theorem endB : [tag i] <:+ Bad d t i := by
  exact ⟨Left d t i ++ J d ++ Q d t i ++ Q d t i,by simp [Bad,Tail]⟩
theorem beginB : D d ++ [tag i] <+: Bad d t i := beginL.trans (prefix_append _ _)

theorem LtoR : Bound (d+1) (Left d t i) (Right d t j) := by
  intro v l r
  have h : 2 :: A d <:+ Left d t i := by
    exact ⟨D d ++ P d t i ++ Q d t i,by simp [Left]⟩
  have q := post_limit h l (fun g => noTwo (r.subset g))
  have z := q.length_le
  rw [lenA] at z
  by_cases f : v.length = d+2
  · rw [q.eq_of_length (by simp [f])] at r
    simp [A,Right,J] at r
  omega

theorem RtoL : Bound (d+1) (Right d t i) (Left d t i) := by
  intro v l r
  have h : D d ++ Q d t i ++ [2] <+: Left d t i := by
    exact ⟨R d ++ Q d t i ++ [2] ++ A d,by simp [Left,P,Q,H]⟩
  have q := pre_limit h r (fun g => noTwo (l.subset g))
  rcases suffix_or_suffix_of_suffix l endR with a|a
  · have b := a.length_le
    simp at b;omega
  have e : D d ++ Q d t i = (D d ++ [tag i]) ++ (Z t ++ R d) := by simp [Q]
  rw [e] at q
  rcases prefix_or_prefix_of_prefix q (prefix_append _ _) with s|s
  · simpa using s.length_le
  obtain ⟨b,hb⟩ := s
  rw [← hb] at a q ⊢
  cases b with
  | nil => simp
  | cons c cs =>
    have sub : c::cs <+: Z t ++ R d := by
      obtain ⟨f,hf⟩ := q
      rw [append_assoc] at hf
      exact ⟨f,append_cancel_left hf⟩
    have z := (suffix_append (D d ++ [tag i]) (c::cs))
    rcases suffix_or_suffix_of_suffix a z with s|s
    · have bad := sub.subset (s.subset (mem_singleton_self (tag i)))
      simp [tag,Z,R,A,J,D] at bad
    · have len := s.length_le
      simp at len
      rw [show c::cs = [tag i] from s.eq_of_length (by simp [len])] at sub
      have bad := sub.subset (mem_singleton_self (tag i))
      simp [tag,Z,R,A,J,D] at bad

theorem otherL (hi : i ≠ j) (h : D d ++ [tag j] <+: w) :
    Bound (d+1) (Left d t i) w := by
  intro v l r
  have m := pre_limit h r (fun g => hi (tagLeft.mp (l.subset g)).symm)
  have := m.length_le
  rw [lenD] at this;omega

theorem endBound {r : Nat} (s : [tag i] <:+ u) (a : tag i ∉ w) : Bound r u w :=
  fun v l p => Nat.le_trans (end_free s a v l p) (Nat.zero_le _)

theorem badPair (hi : i ≠ j) {r : Nat} : Both r (Bad d t i) (Bad d t j) :=
  ⟨endBound endB (fun m => hi (tagBad.mp m)),endBound endB (fun m => hi (tagBad.mp m).symm)⟩

theorem leftPair (hi : i ≠ j) : Both (d+1) (Left d t i) (Left d t j) :=
  ⟨otherL hi beginL,otherL hi.symm beginL⟩
theorem leftRight (hi : i ≠ j) : Both (d+1) (Left d t i) (Right d t j) :=
  ⟨LtoR,endBound endR (fun m => hi (tagLeft.mp m).symm)⟩
theorem rightPair (hi : i ≠ j) : Both (d+1) (Right d t i) (Right d t j) :=
  ⟨endBound endR (fun m => hi (tagRight.mp m)),endBound endR (fun m => hi (tagRight.mp m).symm)⟩
theorem leftBad (hi : i ≠ j) : Both (d+1) (Left d t i) (Bad d t j) :=
  ⟨otherL hi beginB,endBound endB (fun m => hi (tagLeft.mp m).symm)⟩
theorem rightBad (hi : i ≠ j) : Both (d+1) (Right d t i) (Bad d t j) :=
  ⟨endBound endR (fun m => hi (tagBad.mp m)),endBound endB (fun m => hi (tagRight.mp m).symm)⟩
end Overlap
