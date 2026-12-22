import LengthEight.LiftBridge
open List
namespace Overlap.Ordered
open Stars Stars.Passage
variable {L M J : Bag} {a b v x g : W} {F : W → Nat} {d : Nat}

theorem join_max (i : Both v.length (a++v) x) (j : Both v.length (v++b) x) :
    Both v.length (a++v++b) x := by
  constructor
  · intro z s p
    have t : v++b <:+ a++v++b := by rw [append_assoc];exact suffix_append ..
    rcases suffix_or_suffix_of_suffix s t with r|⟨u,rfl⟩
    · exact j.1 _ r p
    obtain ⟨w,e⟩ := s
    rw [←append_assoc] at p ⊢
    rw [←append_assoc,←append_assoc] at e
    have f : u++v <:+ a++v := ⟨w,by rw [←append_assoc];exact append_cancel_right e⟩
    have := i.1 _ f ((prefix_append ..).trans p)
    rw [length_append] at this
    have : u=[] := length_eq_zero_iff.mp (by omega)
    subst u
    exact j.1 _ (suffix_refl _) p
  intro z s p
  rcases prefix_or_prefix_of_prefix p (prefix_append (a++v) b) with r|⟨u,rfl⟩
  · exact i.2 _ s r
  obtain ⟨w,e⟩ := p
  rw [append_assoc] at s
  rw [append_assoc,append_assoc,append_assoc] at e
  have f : v++u <+: v++b := ⟨w,by rw [append_assoc];exact append_cancel_left e⟩
  have := j.2 _ ((suffix_append ..).trans s) f
  rw [length_append] at this
  have : u=[] := length_eq_zero_iff.mp (by omega)
  subst u
  simp only [append_nil] at s ⊢
  exact i.2 _ s (prefix_refl _)

theorem max_next (i : MaxAt v.length ((a++v)::(v++b)::L)) : MaxAt v.length ((a++v++b)::L) := by
  obtain ⟨h,q⟩ := pairwise_cons.mp i
  obtain ⟨t,s⟩ := pairwise_cons.mp q
  exact pairwise_cons.mpr ⟨fun w m => join_max (h _ (mem_cons_of_mem _ m)) (t w m),s⟩

def Long (L : Bag) := ∀ x ∈ L, 8 ≤ x.length

inductive Stage (d : Nat) : Bag → Bag → Prop where
  | perm {L M : Bag} (h : L.Perm M) : Stage d L M
  | join (a v b : W) (L : Bag) (h : v.length=d) :
      Stage d ((a++v)::(v++b)::L) ((a++v++b)::L)
  | trans {L M J : Bag} (i : Stage d L M) (j : Stage d M J) : Stage d L J

theorem Stage.long (t : Stage d L M) (h : Long L) : Long M := by
  induction t with
  | perm p => exact fun _ i => h _ (p.mem_iff.mpr i)
  | trans _ _ i j => exact j (i h)
  | join a v b L _ =>
    intro w m
    rcases mem_cons.mp m with rfl|m
    · have := h _ (mem_cons_self ..)
      rw [length_append];omega
    exact h _ (mem_cons_of_mem _ (mem_cons_of_mem _ m))

theorem Stage.run (t : Stage d L M) (s : MaxAt d L) : Run L M ∧ MaxAt d M := by
  induction t with
  | perm p => exact ⟨.reorder p,(p.pairwise_iff (fun h => ⟨h.2,h.1⟩)).mp s⟩
  | trans _ _ i j =>
    obtain ⟨r,h⟩ := i s
    exact ⟨.trans r (j h).1,(j h).2⟩
  | join a v b L l =>
    rw [←l] at s ⊢
    exact ⟨.join a v b L s,max_next s⟩

theorem split_step (run : Run L M) (s : MaxAt (d+1) L) :
    Stage (d+1) L M ∨ ∃ J, Stage (d+1) L J ∧ MaxAt d J ∧ Run J M := by
  induction run with
  | reorder p => exact .inl (.perm p)
  | trans _ t ih jh =>
    rcases ih s with r|⟨J,f,m,h⟩
    · rcases jh (r.run s).2 with e|⟨J,u,v,h⟩
      · exact .inl (.trans r e)
      exact .inr ⟨_,.trans r u,v,h⟩
    exact .inr ⟨_,f,m,.trans h t⟩
  | join a v b L m =>
    have := ((pairwise_cons.mp s).1 _ (mem_cons_self ..)).1 v (suffix_append ..) (prefix_append ..)
    by_cases k : v.length=d+1
    · exact .inl (.join a v b L k)
    refine .inr ⟨_,.perm (.refl _),?_,.join a v b L m⟩
    apply Pairwise.imp _ m
    intro i j f
    exact ⟨fun _ l r => Nat.le_trans (f.1 _ l r) (by omega),fun _ l r => Nat.le_trans (f.2 _ l r) (by omega)⟩

theorem divide (run : Run L [g]) (s : MaxAt (d+1) L) :
    ∃ J, Stage (d+1) L J ∧ MaxAt d J ∧ Run J [g] := by
  rcases split_step run s with u|u
  · exact ⟨_,u,pairwise_singleton ..,.reorder (.refl _)⟩
  exact u
end Overlap.Ordered
