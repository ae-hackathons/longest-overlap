import LengthEight.Spine
open List
namespace Overlap.Stars.Exchange
open Cuts
variable {a b : Account} {x y h : W} {L M I H : Bag} {T U : List Account}
    {d e : Int} {n : Nat} {opt g : W}

def need (T : List Account) : Int := 175*(T.length : Int) - 13*(letters T : Int)
def Budget (L : Bag) (d : Int) := ∀ T : List Account,
  T.map Account.word = L → T.Pairwise Safe → Credit T (need T - d)

theorem Credit.weaken (p : Credit T d) (q : e ≤ d) : Credit T e := by
  obtain ⟨r,l,u,v,w,z⟩ := p
  exact ⟨r,l,u,v,w,fun f x y => Int.le_trans q (z f x y)⟩

theorem Budget.weaken (p : Budget L d) (q : d ≤ e) : Budget L e := by
  intro T f s
  exact (p T f s).weaken (by omega)

theorem Budget.append (p : Budget L d) (q : Budget M e) : Budget (L++M) (d+e) := by
  intro T f s
  obtain ⟨A,B,rfl,j,k⟩ := split_words f
  obtain ⟨a,b,o⟩ := pairwise_append.mp s
  apply ((p _ j a).append (q _ k b) o).weaken
  simp only [need,letters,total,map_append,length_append,sum_append]
  omega

theorem Budget.perm (p : Budget L d) (q : L.Perm M) : Budget M d := by
  intro T f s
  obtain ⟨U,k,j⟩ := perm_lift (T:=T) (q.trans (by rw [f]))
  apply ((p _ k ((j.pairwise_iff Safe.symm).mpr s)).perm j).weaken
  unfold need letters
  rw [j.length_eq,total_perm _ j];omega

theorem raw (h : ∀ T : List Account, T.map Account.word = L → need T ≤ d) : Budget L d := by
  intro T f s
  apply plain
  intro z
  have p : 0 ≤ bank z T := by
    clear f s
    induction T with
    | nil => simp [bank]
    | cons a T ih =>
      have := floor_weight z a
      simp only [bank,map_cons,sum_cons] at ih ⊢
      omega
  have := h _ f
  omega

theorem solo (w : W) : Budget [w] (175-13*(w.length : Int)) := by
  apply raw
  intro T e
  have u := letters_eq e
  have v := congrArg length e
  simp at u v
  simp [need,u,v]

theorem linked_five (o : Forces 5 x y) : Budget [x,y] (318-13*((x.length : Int)+y.length)) := by
  intro T e s
  match T with
  | [] | [_] | _::_::_::_ => simp at e
  | [a,b] =>
    simp only [map_cons,map_nil,cons.injEq] at e
    obtain ⟨rfl,rfl,_⟩ := e
    apply (five o ((pairwise_cons.mp s).1 b (mem_cons_self ..))).weaken
    simp [need,letters,total]
    omega

theorem two_credit (o : Forces 2 a.word b.word) (s : Safe a b) (f : Sign) :
    12 ≤ bank f [a,b] := by
  have z := o _ _ s.1 s.2
  have := caps a b
  by_cases e : a.cost+b.cost ≤ 2
  · unfold Account.cost at e
    simp only [bank,map_cons,map_nil,sum_cons,sum_nil,weight,
      quietL (a:=a) f (by omega),quietR (a:=a) f (by omega),
      quietL (a:=b) f (by omega),quietR (a:=b) f (by omega)]
    omega
  have := floor_weight f a
  have := floor_weight f b
  simp [bank]
  omega

theorem pair_budget (t : Pair4 h y) : Budget [h,y] 0 := by
  intro T e s
  match T with
  | [] | [_] | _::_::_::_ => simp at e
  | [a,b] =>
    simp only [map_cons,map_nil,cons.injEq] at e
    obtain ⟨rfl,rfl,_⟩ := e
    obtain ⟨l,r,m⟩ := t
    apply plain
    intro f
    have := two_credit (a:=a) (b:=b) (touching m (by omega)) ((pairwise_cons.mp s).1 b (mem_cons_self ..)) f
    simp [need,letters,total,l,r]
    omega

theorem Budget.result (p : Budget L d) (t : Decomp I L) (run : Run L [g]) :
    12*(g.length : Int) ≤ 25*(I.length : Int)+d := by
  obtain ⟨T,e,s,z,_,b⟩ := traceTokens run
  have j := (p T e s).realize (fun a m => t.1 _ (e ▸ mem_map_of_mem m)) b
  have k := letters_eq e
  have v := window_sum (L:=L) (fun _ h => Nat.le_of_lt (t.1 _ h))
  rw [←t.2.length_eq] at v
  have l : T.length = L.length := by rw [←e,length_map]
  unfold need at j
  unfold letters at j k
  omega

theorem Budget.cover (p : Budget L d) (t : Decomp I L) (nd : I.Nodup)
    (c : Covers I opt) (pos : 7 ≤ opt.length) (run : Run L [g]) :
    12*(g.length : Int)+175 ≤ 25*(opt.length : Int)+d := by
  have k := p.result t run
  have v := shortfall t nd c
  have i := window_sum (L:=L) (fun _ h => Nat.le_of_lt (t.1 _ h))
  rw [←t.2.length_eq] at i
  omega
end Overlap.Stars.Exchange
