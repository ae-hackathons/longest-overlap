import LengthEight.Stress
open List
namespace Overlap.Ordered
open Stars Stars.Cuts
variable {I J : Bag} {x y v w z opt g : W} {n : Nat}

abbrev Uniform (I : Bag) := ∀ x ∈ I, x.length = 8
def ov (x y : W) := hit x y 7

def sumPath {α : Type} (f : α → α → Nat) : List α → Nat
  | [] => 0
  | [_] => 0
  | x::y::L => f x y + sumPath f (y::L)

abbrev gain := sumPath ov
def Best (I J : Bag) := I.Perm J ∧ ∀ K, I.Perm K → gain K ≤ gain J

theorem realizes_hit (l : n ≤ x.length) (m : n ≤ y.length) :
    hit x y n ≤ n ∧ ∃ z : W, z <:+ x ∧ z <+: y ∧ z.length = hit x y n := by
  induction n with
  | zero => exact ⟨.refl,[],nil_suffix,nil_prefix,rfl⟩
  | succ n ih =>
    rw [hit]
    split
    next t =>
      refine ⟨.refl,x.drop (x.length-(n+1)),drop_suffix ..,?_,by rw [length_drop];omega⟩
      rw [t.1]
      exact take_prefix ..
    obtain ⟨u,h⟩ := ih (by omega) (by omega)
    exact ⟨by omega,h⟩

theorem best_hit (p : z <:+ x) (q : z <+: y) (l : z.length ≤ n) :
    z.length ≤ hit x y n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [hit]
    split
    · exact l
    next e =>
      apply ih
      apply Nat.le_of_not_gt
      intro h
      have f := p.length_le
      rw [suffix_iff_eq_drop] at p
      rw [prefix_iff_eq_take] at q
      have u : z.length = n+1 := by omega
      rw [u] at p q
      exact e ⟨p.symm.trans q,by omega⟩

theorem overlap (a : x.length = 8) (b : y.length = 8) :
    ov x y ≤ 7 ∧ ∃ z : W, z <:+ x ∧ z <+: y ∧ z.length = ov x y :=
  realizes_hit (by omega) (by omega)

theorem spell_order (u : Uniform (x::I)) :
    ∃ w : W, x <+: w ∧ Covers (x::I) w ∧ w.length + gain (x::I) = 8*(x::I).length := by
  induction I generalizing x with
  | nil =>
    exact ⟨x,prefix_refl _,by simp [Covers],by simp [gain,sumPath,u _ (mem_cons_self ..)]⟩
  | cons y I ih =>
    have t : Uniform (y::I) := fun w m => u w (mem_cons_of_mem _ m)
    obtain ⟨v,p,c,h⟩ := ih t
    have a := u _ (mem_cons_self ..)
    obtain ⟨_,z,⟨r,e⟩,q,d⟩ := overlap a (t _ (mem_cons_self ..))
    have f : x <+: r++v := by
      rw [←e]
      obtain ⟨b,rfl⟩ := q.trans p
      exact ⟨b,append_assoc ..⟩
    refine ⟨r++v,f,?_,?_⟩
    · intro w m
      rcases mem_cons.mp m with rfl|m
      · exact f.isInfix
      exact (c _ m).trans (suffix_append r v).isInfix
    have l := congrArg length e
    rw [length_append] at l
    simp only [length_append,length_cons,gain,sumPath] at h ⊢
    omega

theorem spell (u : Uniform I) : ∃ w : W, Covers I w ∧ w.length + gain I = 8*I.length := by
  cases I with
  | nil => exact ⟨[],by simp [Covers],rfl⟩
  | cons x I =>
    obtain ⟨w,_,a,b⟩ := spell_order u
    exact ⟨w,a,b⟩

theorem advance (e : x = v.take 8) (l : x.length = 8) (s : w <:+ v.drop 1)
    (t : y = w.take 8) : w.length + 8 ≤ v.length + ov x y := by
  obtain ⟨z,f⟩ := s
  have len := congrArg length f
  rw [length_append,length_drop] at len
  have m := (show x <+: v by rw [e];exact take_prefix ..).length_le
  have q : x.drop (z.length+1) <+: y := by
    rw [e,drop_take,show z.length+1 = 1+z.length by omega,←drop_drop,←f,drop_left,t]
    rw [←Nat.min_eq_left (show 8-(1+z.length) ≤ 8 by omega),←take_take]
    exact take_prefix ..
  have h := best_hit (n:=7) (drop_suffix ..) q (by rw [length_drop];omega)
  rw [length_drop] at h
  unfold ov;omega

inductive Visits : Bag → W → Prop where
  | last {v : W} (l : 8 ≤ v.length) : Visits [v.take 8] v
  | step {I : Bag} {v w : W} (l : 8 ≤ v.length) (s : w <:+ v.drop 1)
      (t : Visits I w) : Visits (v.take 8::I) v

theorem order (nd : I.Nodup) (u : Uniform I) (c : Covers I v) (ne : I ≠ []) :
    ∃ w : W, ∃ J : Bag, w <:+ v ∧ I.Perm (w.take 8::J) ∧ Visits (w.take 8::J) w ∧
      8*I.length ≤ w.length + gain (w.take 8::J) := by
  generalize el : v.length = n
  induction n using Nat.strongRecOn generalizing v I with
  | ind n ih =>
    subst n
    obtain ⟨z,m⟩ := exists_mem_of_ne_nil _ ne
    have vl := (c _ m).length_le
    rw [u _ m] at vl
    let x := v.take 8
    let J := I.erase x
    have sl : (v.drop 1).length < v.length := by simp;omega
    have q : Covers J (v.drop 1) := Passage.skip nd u c
    by_cases i : x ∈ I
    · have e : I.Perm (x::J) := perm_cons_erase i
      have b : I.length = J.length + 1 := e.length_eq
      by_cases k : J = []
      · rw [k] at b e
        exact ⟨v,[],suffix_refl _,e,.last vl,by simp at b;omega⟩
      obtain ⟨w,K,s,p,h,a⟩ := ih _ sl (nd.erase _) (fun _ l => u _ (erase_subset l)) q k rfl
      refine ⟨v,_,suffix_refl _,e.trans (p.cons x),.step vl s h,?_⟩
      have j := advance (x:=v.take 8) (y:=w.take 8) rfl (u _ i) s rfl
      simp only [gain,sumPath] at a ⊢
      unfold J x at *
      omega
    have e : J = I := erase_of_not_mem i
    rw [e] at q
    obtain ⟨w,K,a,d,g,h⟩ := ih _ sl nd u q ne rfl
    exact ⟨w,K,a.trans (drop_suffix ..),d,g,h⟩
end Overlap.Ordered
