import LengthEight.Reduction
open List
namespace Overlap

def first (w : W) := w.take 7
def lastV (w : W) := w.drop (w.length - 7)
def Balanced (I : Bag) := ∀ z, (I.map first).count z = (I.map lastV).count z
def Connected (I : Bag) := ∀ P : W → Prop,
  (∀ a ∈ I, ∀ b ∈ I, lastV a = first b → (P a ↔ P b)) →
  ∀ a ∈ I, ∀ b ∈ I, P a ↔ P b

variable {x y u w : W} {I L : Bag}
theorem head_edge (a : Nat) (h : 7 ≤ w.length) :
    first (a::w.take 7) = first (a::w) ∧ lastV (a::w.take 7) = first w ∧
    lastV (a::w) = lastV w := by
  simp only [first,lastV,length_cons,length_take,Nat.min_eq_left h]
  rw [show w.length+1-7=(w.length-7)+1 by omega,drop_succ_cons]
  simp [take_succ_cons,take_take]

theorem flow (z : W) (l : 7 ≤ w.length) :
    ((windows 7 w).map first).count z + [lastV w].count z =
    ((windows 7 w).map lastV).count z + [first w].count z := by
  induction w with
  | nil => contradiction
  | cons a w ih =>
    by_cases h : 7 ≤ w.length
    · obtain ⟨e,f,g⟩ := head_edge a h
      rw [front a h,map_cons,map_cons,e,f,g]
      have := ih h
      simp only [count_cons,count_nil] at this ⊢
      omega
    · have e : (a::w).length = 7 := by simp at l ⊢;omega
      have f : lastV (a::w) = first (a::w) := by
        unfold lastV first
        rw [e,Nat.sub_self,drop_zero,←e,take_length]
      rw [f,short (Nat.le_of_eq e)];rfl

theorem balance_transfer (d : Decomp I L) (h : Balanced I) : Balanced L := by
  intro z
  have e := h z
  rw [(d.2.map first).count_eq,(d.2.map lastV).count_eq] at e
  suffices ((L.flatMap (windows 7)).map first).count z + (L.map lastV).count z =
      ((L.flatMap (windows 7)).map lastV).count z + (L.map first).count z by omega
  have l := d.1
  clear d h e
  induction L with
  | nil => rfl
  | cons w L ih =>
    have i := ih (fun x m => l x (mem_cons_of_mem _ m))
    have g := flow z (Nat.le_of_lt (l _ (mem_cons_self ..)))
    simp only [flatMap_cons,map_append,count_append,map_cons,count_cons,count_nil] at g ⊢
    omega

theorem touch (hx : 7 ≤ x.length) (e : lastV x = first y) :
    ¬ Bound 6 x y := by
  intro h
  have f : lastV x <+: y := e ▸ take_prefix 7 y
  have z := h (lastV x) (drop_suffix ..) f
  simp only [lastV,length_drop] at z
  omega

theorem closed_all (r : Ready I L) (b : Balanced I) : ∀ x ∈ L, ClosedAt 7 x := by
  intro x hx
  have h := balance_transfer r.1 b (lastV x)
  have pos : 0 < (L.map lastV).count (lastV x) := count_pos_iff.mpr (mem_map_of_mem hx)
  rw [←h] at pos
  obtain ⟨y,hy,e⟩ := mem_map.mp (count_pos_iff.mp pos)
  have l := Nat.le_of_lt (r.1.1 _ hx)
  suffices x=y by
    subst y
    refine ⟨first x,by simp [first,l],take_prefix ..,?_⟩
    rw [e]
    exact drop_suffix ..
  have m := r.2
  clear h pos r b
  induction L with
  | nil => contradiction
  | cons w L ih =>
    obtain ⟨i,j⟩ := pairwise_cons.mp m
    rcases mem_cons.mp hx with rfl|hx'
    · rcases mem_cons.mp hy with rfl|hy'
      · rfl
      exact (touch l e.symm (i y hy').1).elim
    rcases mem_cons.mp hy with rfl|hy'
    · exact (touch l e.symm (i x hx').2).elim
    exact ih hx' hy' j
theorem connected_windows (w : W) : Connected (windows 7 w) := by
  induction w with
  | nil => simp [Connected,windows]
  | cons a w ih =>
    by_cases h : 7 ≤ w.length
    · rw [front a h]
      intro P f
      have i := ih P (fun x m y n => f x (mem_cons_of_mem _ m) y (mem_cons_of_mem _ n))
      have step : ∀ y ∈ windows 7 w, P (a::w.take 7) ↔ P y := by
        intro y my
        have e := (head_edge a h).2.1
        have u : w.take 8 ∈ windows 7 w := by
          have t := (win_iff.mp my).2.length_le
          have s := (win_iff.mp my).1
          exact win_iff.mpr ⟨by simp;omega,(take_prefix _ _).isInfix⟩
        have t : lastV (a::w.take 7) = first (w.take 8) := by rw [e];simp [first,take_take]
        exact (f _ (mem_cons_self ..) _ (mem_cons_of_mem _ u) t).trans (i _ u _ my)
      intro x mx y my
      rcases mem_cons.mp mx with rfl|mx'
      · rcases mem_cons.mp my with rfl|my'
        · rfl
        exact step y my'
      rcases mem_cons.mp my with rfl|my'
      · exact (step x mx').symm
      exact i x mx' y my'
    · rw [short (K:=7) (w:=a::w) (by simp;omega)]
      simp [Connected]

theorem connected_perm (p : I.Perm L) (h : Connected I) : Connected L :=
  fun P f x mx y my => h P (fun a u b v => f a (p.mem_iff.mp u) b (p.mem_iff.mp v))
    x (p.mem_iff.mpr mx) y (p.mem_iff.mpr my)

theorem closed_windows (hc : ClosedAt 7 w) : Balanced (windows 7 w) := by
  obtain ⟨z,l,p,s⟩ := hc
  have u := p.length_le
  have he : first w = lastV w := by
    rw [prefix_iff_eq_take] at p
    rw [suffix_iff_eq_drop] at s
    rw [l] at p s
    exact p.symm.trans s
  intro v
  have t := flow (w:=w) v (by omega)
  rw [he] at t
  omega

theorem win_ne (h : 7 < w.length) : ∃ a, a ∈ windows 7 w := by
  refine ⟨w.take 8,win_iff.mpr ⟨?_,(take_prefix _ _).isInfix⟩⟩
  simp;omega

theorem overlap_witness (i : x ∈ windows 7 w) (j : y ∈ windows 7 u)
    (e : lastV x = first y) : ∃ z : W, z.length = 7 ∧ z <:+: w ∧ z <:+: u := by
  obtain ⟨l,t⟩ := win_iff.mp i
  refine ⟨lastV x,by simp [lastV,l],(drop_suffix ..).isInfix.trans t,?_⟩
  rw [e]
  exact (take_prefix ..).isInfix.trans (win_iff.mp j).2

theorem six_from_graph (r : Ready I L) (nd : I.Nodup) (b : Balanced I)
    (c : Connected I) (long : ∀ x ∈ L, 13 ≤ x.length) (many : 1 < L.length) : Six L := by
  have cl := closed_all r b
  have cn := connected_perm r.1.2 c
  intro x hx
  refine ⟨long _ hx,?_⟩
  intro _
  apply Classical.byContradiction
  intro no
  have inside : ∀ a ∈ windows 7 x, a ∈ L.flatMap (windows 7) :=
    fun _ h => mem_flatMap.mpr ⟨x,hx,h⟩
  have prop : ∀ a ∈ L.flatMap (windows 7), ∀ u ∈ L.flatMap (windows 7),
      lastV a = first u → (a ∈ windows 7 x ↔ u ∈ windows 7 x) := by
    intro a ma u mu e
    obtain ⟨y,my,j⟩ := mem_flatMap.mp mu
    obtain ⟨z,mz,i⟩ := mem_flatMap.mp ma
    constructor
    · intro v
      by_cases eq : x=y
      · exact eq.symm ▸ j
      exact (no ⟨y,my,eq,cl _ hx,cl _ my,overlap_witness v j e⟩).elim
    · intro v
      by_cases eq : x=z
      · exact eq.symm ▸ i
      obtain ⟨t,l,k,f⟩ := overlap_witness i v e
      exact (no ⟨z,mz,eq,cl _ hx,cl _ mz,t,l,f,k⟩).elim
  obtain ⟨a,ma⟩ := win_ne (r.1.1 _ hx)
  have sub : L.flatMap (windows 7) ⊆ windows 7 x :=
    fun u mu => (cn (fun t => t ∈ windows 7 x) prop _ (inside a ma) _ mu).mp ma
  have size := sublen (r.1.2.nodup_iff.mp nd) sub
  obtain ⟨p,q,eq⟩ := mem_iff_append.mp hx
  have z : ∀ y ∈ p++q, 7 < y.length := by
    intro y my
    apply r.1.1
    rw [eq];simp at my ⊢;exact my.imp_right Or.inr
  have nz : 0 < ((p++q).flatMap (windows 7)).length := by
    have cnt : 0 < (p++q).length := by rw [eq] at many;simp at many ⊢;omega
    generalize p++q = k at z cnt ⊢
    cases k with
    | nil => contradiction
    | cons y k =>
      have := z y (mem_cons_self ..)
      simp;omega
  rw [eq,flatMap_append,flatMap_cons,length_append,length_append] at size
  rw [flatMap_append,length_append] at nz
  omega
/-- Only properties of the original eight-letter inputs. -/
def SmallCircuit (I : Bag) := ∃ x : W, 7 < x.length ∧ x.length ≤ 12 ∧
    ClosedAt 7 x ∧ (windows 7 x).Nodup ∧ windows 7 x ⊆ I

theorem necessary_cycle {opt g : W} (h : Beats I opt g)
    (b : Balanced I) (c : Connected I) : SmallCircuit I := by
  obtain ⟨L,r,s⟩ := split_any h.1 h.2.1 h.2.2.2.1
  obtain ⟨no,_,lt⟩ := obstacles h r s
  have many : 1 < L.length := by omega
  apply Classical.byContradiction
  intro absent
  refine no (six_from_graph r h.1 b c ?_ many)
  intro x m
  apply Classical.byContradiction
  intro short
  have p := r.1.2
  have clean := p.nodup_iff.mp h.1
  have sub : windows 7 x ⊆ I :=
    fun _ u => p.mem_iff.mpr (mem_flatMap.mpr ⟨x,m,u⟩)
  refine absent ⟨x,r.1.1 _ m,by omega,closed_all r b x m,?_,sub⟩
  obtain ⟨a,d,e⟩ := mem_iff_append.mp m
  rw [e,flatMap_append,flatMap_cons] at clean
  exact (nodup_append.mp (nodup_append.mp clean).2.1).1

/-- All tie choices, a growing alphabet, and no hypothesis on how the
    strings are assembled. The exclusion is on the input graph alone. -/
theorem girth_six {opt g : W} (nd : I.Nodup) (uniform : ∀ w ∈ I, w.length = 8)
    (b : Balanced I) (c : Connected I) (large : ¬ SmallCircuit I)
    (cover : Covers I opt) (run : Run I [g]) : 12*g.length ≤ 25*opt.length :=
  Nat.le_of_not_lt (fun e => large (necessary_cycle ⟨nd,uniform,cover,run,e⟩ b c))

theorem circular_six {opt g : W} (cl : ClosedAt 7 w) (nd : (windows 7 w).Nodup)
    (large : ¬ SmallCircuit (windows 7 w))
    (cover : Covers (windows 7 w) opt) (run : Run (windows 7 w) [g]) :
    12*g.length ≤ 25*opt.length :=
  girth_six nd (fun _ m => (win_iff.mp m).1) (closed_windows cl)
    (connected_windows _) large cover run
end Overlap
