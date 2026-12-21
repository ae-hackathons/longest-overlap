import LengthEight.Mixed
open List
namespace Overlap.Stars
variable {L I : Bag} {T : List Account} {h g opt : W}

theorem small_host_cost (e : Attachments h L) (l : h.length ≤ 14)
    (nd : Clean 7 (h::L)) (eq : T.map Account.word = h::L)
    (u : T.Pairwise Safe) : Paid T 174 := by
  cases T with
  | nil => contradiction
  | cons a T =>
    obtain ⟨rfl,rfl⟩ := cons.inj eq
    let f := fun b : Account => decide (b.word.length ≤ 10)
    let A := T.filter f
    let B := T.filter (fun b => !f b)
    have perm : (A++B).Perm T := filter_append_perm f _
    have k := (perm.map Account.word).flatMap_right (windows 7)
    unfold Clean at nd
    rw [flatMap_cons,nodup_append] at nd
    have n := k.nodup_iff.mpr nd.2.1
    rw [map_append,flatMap_append,nodup_append] at n
    have t := (pairwise_cons.mp u).2
    have ea : Attachments a.word (A.map Account.word) := by
      refine ⟨e.1,e.2.1,?_⟩
      intro w m
      obtain ⟨b,p,rfl⟩ := mem_map.mp m
      exact e.2.2 _ (mem_map_of_mem (mem_filter.mp p).1)
    have ew : ∀ w ∈ A.map Account.word, w.length ≤ 10 := by
      intro w m
      obtain ⟨b,p,rfl⟩ := mem_map.mp m
      exact of_decide_eq_true (mem_filter.mp p).2
    have r : Rim (fun _ => 0) a.word (A.map Account.word) := by
      apply rim_of ea
      intro x mx y my d
      have := ew x mx
      have := ew y my
      unfold Allows Crowded
      omega
    have eb : Star a.word (B.map Account.word) := by
      refine ⟨Nat.lt_of_lt_of_le (by decide) e.1,?_⟩
      intro w m
      obtain ⟨b,p,rfl⟩ := mem_map.mp m
      obtain ⟨j,v⟩ := mem_filter.mp p
      simp [f] at v
      exact ⟨v,(e.2.2 _ (mem_map_of_mem j)).2⟩
    have s := rim_leaves (T:=A) r n.1 (t.filter _)
    rw [flat_charge,Nat.mul_zero,Nat.add_zero] at s
    have z := circular_leaves (T:=B) eb (Nat.le_trans (by decide) e.1) e.2.1 n.2.1 (t.filter _)
    have q := (s.append z).perm perm
    have := e.1
    simp only [Paid,letters,total,map_cons,sum_cons,length_cons] at q ⊢
    omega

theorem by_cost {n : Nat} (e : Attachments h L)
    (nd : Clean 7 (h::L)) (c : Covers ((h::L).flatMap (windows 7)) opt)
    (run : Run (h::L) [g])
    (cost : ∀ T : List Account, T.map Account.word = h::L → T.Pairwise Safe → Paid T n) :
    12*g.length + 175 ≤ 25*opt.length + n := by
  obtain ⟨T,y,u,b⟩ := ledger run
  have r := cost T y u
  have v := shortfall ⟨e.long,Perm.refl _⟩ nd c
  have z := letters_eq y
  have l : T.length = (h::L).length := by rw [←y,length_map]
  have m := (c _ (mem_flatMap.mpr ⟨h,mem_cons_self ..,(win_ne (e.long _ (mem_cons_self ..))).choose_spec⟩)).length_le
  have := (win_iff.mp (win_ne (e.long _ (mem_cons_self ..))).choose_spec).1
  unfold Paid at r
  unfold letters at z r
  omega

theorem small_host (e : Attachments h L) (l : h.length ≤ 14)
    (nd : Clean 7 (h::L)) (c : Covers ((h::L).flatMap (windows 7)) opt)
    (run : Run (h::L) [g]) : 12*g.length + 1 ≤ 25*opt.length := by
  have := by_cost e nd c run (n:=174) (fun _ y u => small_host_cost e l nd y u)
  omega

theorem all_lengths (check : Mixed.LocalCoverage)
    (e : Attachments h L) (nd : Clean 7 (h::L))
    (c : Covers ((h::L).flatMap (windows 7)) opt) (run : Run (h::L) [g]) :
    12*g.length + 1 ≤ 25*opt.length := by
  by_cases l : h.length ≤ 14
  · exact small_host e l nd c run
  have := by_cost e nd c run (n:=84-2*(h.length-7)/9)
    (fun _ y u => Mixed.mixed_cost check e (by omega) nd u y)
  omega

theorem long_funded (a : Star h L) (u : 343 ≤ h.length) (n : Clean 7 (h::L)) :
    Funded (h::L) := by
  intro T e t
  have k := round_star a (by omega) n e t
  unfold Paid at k
  omega

theorem mixed_funded (check : Mixed.LocalCoverage)
    (a : Attachments h L) (u : 385 ≤ h.length) (n : Clean 7 (h::L)) :
    Funded (h::L) := by
  intro T e t
  have k := Mixed.mixed_cost check a (by omega) n t e
  unfold Paid at k
  omega
end Overlap.Stars
