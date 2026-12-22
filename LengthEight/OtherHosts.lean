import LengthEight.Nine
open List
namespace Overlap.Stars.Exchange
variable {h y b : W} {p q i d : Nat} {a c z : Account}

/-- Three directional inequalities along an ordered pair of sites. -/
theorem ordered_three {P : Nat} (lh : h.length = P+7) (ly : y.length = p+7) (lb : b.length = q+7)
    (cy : ClosedAt 7 y) (cb : ClosedAt 7 b) (ch : ClosedAt 7 h)
    (py : 0 < p) (pb : 0 < q) (k : P+p+q = 19)
    (r : Spot h y i) (t : Spot h b (i+d))
    {u v w : Nat} (hy : Bound u h y) (yb : Bound v y b) (bh : Bound w b h) :
    2 ≤ u+v+w := by
  obtain ⟨j,o,f⟩ := leftAlign cy ly py r
  obtain ⟨m,n,g⟩ := leftAlign cb lb pb t
  have x := overlap (u:=i) (n:=7) (p:=P) ch cy lh ly (Nat.le_of_lt o) (by omega)
    (fun l h => (f l h).symm) hy
  have z := overlap (u:=m) (v:=i+d) (n:=7) (q:=P) cb ch lb lh (by have := t.1;omega)
    (by omega) g bh
  have y' := overlap (u:=j+d) (v:=m) (n:=7-d) cy cb ly lb (Nat.le_of_lt n) (by omega)
    (fun l h => by rw [Nat.add_assoc,f _ (by omega),g _ (by omega),Nat.add_assoc]) yb
  omega


theorem three_cost (p : Meets z.word a.word) (q : Meets z.word c.word)
    (l : 7 < z.word.length) (x : 7 < a.word.length) (y : 7 < c.word.length)
    (n : z.word.length+a.word.length+c.word.length = 40)
    (s : [z,a,c].Pairwise Safe) : 2 ≤ z.cost+a.cost+c.cost := by
  obtain ⟨i,u⟩ := locate ⟨p.2.1,p.1,by obtain ⟨w,h,e,j⟩ := p.2.2;exact ⟨w,h,j,e⟩⟩
  obtain ⟨j,v⟩ := locate ⟨q.2.1,q.1,by obtain ⟨w,h,e,j⟩ := q.2.2;exact ⟨w,h,j,e⟩⟩
  have ha := (pairwise_cons.mp s).1 _ (mem_cons_self ..)
  have hb := (pairwise_cons.mp s).1 c (by simp)
  have ab := (pairwise_cons.mp (pairwise_cons.mp s).2).1 _ (mem_cons_self ..)
  by_cases k : i ≤ j
  · have t : Spot z.word c.word (i+(j-i)) := by rwa [Nat.add_sub_of_le k]
    have f := ordered_three (P:=z.word.length-7) (p:=a.word.length-7) (q:=c.word.length-7)
      (by omega) (by omega) (by omega) p.2.1 q.2.1 p.1 (by omega) (by omega)
      (by omega) u t ha.1 ab.1 hb.2
    unfold cap at f
    unfold Account.cost
    omega
  have t : Spot z.word a.word (j+(i-j)) := by rwa [Nat.add_sub_of_le (by omega : j ≤ i)]
  have f := ordered_three (P:=z.word.length-7) (p:=c.word.length-7) (q:=a.word.length-7)
    (by omega) (by omega) (by omega) q.2.1 p.2.1 p.1 (by omega) (by omega)
    (by omega) v t hb.1 ab.2 ha.2
  unfold cap at f
  unfold Account.cost
  omega


theorem triple_price (f : Sign) (z a c : Account) :
    16*((z.cost : Int)+a.cost+c.cost) ≤ 3*bank f [z,a,c] := by
  have := floor_weight f z
  have := floor_weight f a
  have := floor_weight f c
  simp [bank]
  omega

theorem any_three (p : Meets h y) (q : Meets h b) (l : 7 < h.length)
    (x : 7 < y.length) (r : 7 < b.length)
    (n : 40 ≤ h.length+y.length+b.length) : Budget [h,y,b] (-5) := by
  intro T e s
  match T with
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at e
  | [z,a,c] =>
    simp only [map_cons,map_nil,cons.injEq] at e
    obtain ⟨rfl,rfl,rfl,_⟩ := e
    apply plain
    intro f
    have := triple_price f z a c
    simp [need,letters,total]
    by_cases k : z.word.length+a.word.length+c.word.length = 40
    · have := three_cost p q l x r k s
      omega
    omega

theorem any_two (p : Meets h y) (l : 26 ≤ h.length+y.length) : Budget [h,y] 0 := by
  intro T e s
  match T with
  | [] | [_] | _::_::_::_ => simp at e
  | [a,b] =>
    simp only [map_cons,map_nil,cons.injEq] at e
    obtain ⟨rfl,rfl,_⟩ := e
    apply plain
    intro f
    simp [need,letters,total]
    by_cases k : a.word.length+b.word.length = 26
    · have := two_credit (a:=a) (b:=b) (touching p (by omega)) ((pairwise_cons.mp s).1 b (mem_cons_self ..)) f
      omega
    have := floor_weight f a
    have := floor_weight f b
    simp [bank];omega

theorem longer (p : Meets h y) (q : Meets h b) (x : y.length = 11) (r : b.length = 12)
    (lh : 16 ≤ h.length) (nd : Clean 7 [h,y,b]) : Budget [h,y,b] (-5) := by
  by_cases j : h.length = 16
  · unfold Clean at nd
    rw [flatMap_cons,nodup_append] at nd
    have o : ∀ u ∈ [y,b], ¬CommonEdge h u := by
      rintro u m ⟨e,i,k⟩
      exact nd.2.2 _ i _ (mem_flatMap.mpr ⟨u,m,k⟩) rfl
    have g := nine_near j x r p q (o y (by simp)) (o b (by simp))
    exact ((solo h).append (linked_five g)).weaken (by omega)
  exact any_three p q (by omega) (by omega) (by omega) (by omega)

theorem near_host (lh : 15 ≤ h.length) (x : y.length = 11) (t : b.length = 12)
    (u : ClosedAt 7 y) (v : ClosedAt 7 b)
    (r : Spot h y i) (s : Spot h b (i+d)) (k : d ≤ 1) : Budget [h,y,b] (-1) := by
  have q := nearby (p:=4) (q:=5) (n:=5) u v x t (by decide) (by decide) r s k (by decide)
  exact ((solo h).append (linked_five q)).weaken (by omega)
end Overlap.Stars.Exchange
