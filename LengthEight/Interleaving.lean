import LengthEight.Credit
open List
namespace Overlap

/-- A common vertex and at least twelve steps in total. -/
def Linked (x y : W) := ClosedAt 7 x ∧ ClosedAt 7 y ∧
    (∃ u : W, u.length = 7 ∧ u <:+: x ∧ u <:+: y) ∧
    26 ≤ x.length+y.length

def Meets (x y : W) := ClosedAt 7 x ∧ ClosedAt 7 y ∧
    (∃ u : W, u.length = 7 ∧ u <:+: x ∧ u <:+: y)

variable {a b : Account} {x y w : W} {T : List Account} {L R : Bag}

theorem incident (m : Meets a.word b.word) (s : Safe a b) :
    28 ≤ a.word.length+b.word.length+a.cost+b.cost := by
  obtain ⟨ha,hb,u,l,⟨p,q,e⟩,⟨v,z,f⟩⟩ := m
  have i := s.1
  have j := s.2
  rw [←e] at ha i j ⊢
  rw [←f] at hb i j ⊢
  have h := through ha hb l i
  have g := through hb ha l j
  have := caps a b
  simp only [length_append,l]
  omega

theorem charged (m : Linked a.word b.word) (s : Safe a b) :
    12*(a.word.length + b.word.length) + 350 ≤
      25*(a.word.length + b.word.length) + 6*(a.cost + b.cost) := by
  obtain ⟨h,i,j,k⟩ := m
  have := incident ⟨h,i,j⟩ s
  omega

inductive Grouped : Bag → Prop where
  | nil : Grouped []
  | solo {x : W} {L : Bag} (h : 14 ≤ x.length) (rest : Grouped L) : Grouped (x::L)
  | pair {x y : W} {L : Bag} (h : Linked x y) (rest : Grouped L) : Grouped (x::y::L)

def letters (T : List Account) := total (fun a => a.word.length) T

set_option maxRecDepth 4000 in
theorem budget (p : Grouped L) (e : T.map Account.word = L) (s : T.Pairwise Safe) :
    12 * letters T + 175*T.length ≤ 25 * letters T + 6*total Account.cost T := by
  induction p generalizing T with
  | nil =>
    simp at e
    simp [e,letters,total]
  | solo h _ ih =>
    cases T with
    | nil => contradiction
    | cons a T =>
      obtain ⟨rfl,f⟩ := cons.inj e
      have q := ih f (pairwise_cons.mp s).2
      simp only [letters,total,map_cons,sum_cons,length_cons] at q ⊢
      omega
  | pair h _ ih =>
    cases T with
    | nil => contradiction
    | cons a T =>
      obtain ⟨rfl,f⟩ := cons.inj e
      cases T with
      | nil => contradiction
      | cons b T =>
        obtain ⟨rfl,g⟩ := cons.inj f
        obtain ⟨u,v⟩ := pairwise_cons.mp s
        have z := charged h (u b (mem_cons_self ..))
        have q := ih g (pairwise_cons.mp v).2
        simp only [letters,total,map_cons,sum_cons,length_cons] at q ⊢
        omega

theorem letters_eq (e : T.map Account.word = L) : letters T = (L.map length).sum := by
  subst L
  simp [letters,total,Function.comp_def]

theorem interleaved (p : Grouped L) (h : Run L [w]) :
    12*w.length + 175*L.length ≤ 25*(L.map length).sum := by
  obtain ⟨T,e,s,c⟩ := ledger h
  have g := budget p e s
  have i := letters_eq e
  have j : T.length = L.length := by rw [←e,length_map]
  unfold letters at g i
  omega

theorem window_sum (q : ∀ x ∈ L, 7 ≤ x.length) :
    (L.flatMap (windows 7)).length + 7*L.length = (L.map length).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have l := ih (fun y m => q _ (mem_cons_of_mem _ m))
    have r := q _ (mem_cons_self ..)
    simp only [flatMap_cons,length_append,size,length_cons,map_cons,sum_cons];omega

theorem Grouped.long (p : Grouped L) : ∀ x ∈ L, 7 ≤ x.length := by
  induction p with
  | nil => simp
  | solo h _ ih =>
    intro z m
    rcases mem_cons.mp m with rfl|m
    · omega
    exact ih z m
  | pair h _ ih =>
    obtain ⟨⟨_,l,i,_⟩,⟨_,k,j,_⟩,_⟩ := h
    intro z m
    rcases mem_cons.mp m with rfl|m
    · exact l ▸ i.length_le
    rcases mem_cons.mp m with rfl|m
    · exact k ▸ j.length_le
    exact ih z m

/-- No assumptions on the order of joins, including across different pairs. -/
theorem paired_ceiling (p : Grouped L) (h : Run L [w]) :
    12*w.length ≤ 25*(L.flatMap (windows 7)).length := by
  have := interleaved p h
  have := window_sum p.long
  omega

theorem paired_ratio {opt : W} (p : Grouped L) (h : Run L [w])
    (distinct : Clean 7 L) (cover : Covers (L.flatMap (windows 7)) opt) :
    12*w.length ≤ 25*(opt.length - 7) := by
  have sub : L.flatMap (windows 7) ⊆ windows 7 opt := by
    intro z m
    obtain ⟨y,_,f⟩ := mem_flatMap.mp m
    exact win_iff.mpr ⟨(win_iff.mp f).1,cover _ m⟩
  have l := sublen distinct sub
  rw [size] at l
  have := paired_ceiling p h
  omega
end Overlap
