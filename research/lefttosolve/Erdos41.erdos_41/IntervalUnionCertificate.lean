module
prelude
public import RankedGapExpansion
public import GapCharacterization
public import Init.Data.List.Sort.Lemmas
public import Init.Data.List.Find

@[expose] public section
namespace Erdos41.IntervalUnionCertificate
open ListTripleBridge

/-- Disjoint intervals giving all sums with the interval [0,m). -/
def points (m a : Nat) : List Nat → List Nat
  | [] => List.range' a m
  | b::t => List.range' a (min m (b-a)) ++ points m b t

def short (m a : Nat) : List Nat → List Nat
  | [] => []
  | b::t => if b-a<m then (b-a)::short m b t else short m b t

theorem membership (m a : Nat) (t : List Nat) (asc : (a::t).Pairwise (· < ·)) (z : Nat) :
    z∈points m a t ↔ ∃ x∈a::t, x≤z ∧ z<x+m := by
  induction t generalizing a with
  | nil => simp [points,List.mem_range'_1]
  | cons b t ih =>
    obtain ⟨above,tail⟩ := List.pairwise_cons.mp asc
    have ab := above b List.mem_cons_self
    rw [points,List.mem_append,List.mem_range'_1,ih b tail]
    constructor
    · rintro (⟨az,cap⟩|⟨x,hx,bounds⟩)
      · exact ⟨a,List.mem_cons_self,az,by omega⟩
      · exact ⟨x,List.mem_cons_of_mem a hx,bounds⟩
    · rintro ⟨x,hx,lo,hi⟩
      rcases List.mem_cons.mp hx with rfl|hx
      · by_cases hb : z<b
        · exact Or.inl ⟨lo,by omega⟩
        · exact Or.inr ⟨b,List.mem_cons_self,by omega,by omega⟩
      · exact Or.inr ⟨x,hx,lo,hi⟩

theorem distinct (m a : Nat) (t : List Nat) (asc : (a::t).Pairwise (· < ·)) :
    (points m a t).Nodup := by
  induction t generalizing a with
  | nil => exact List.nodup_range'
  | cons b t ih =>
    obtain ⟨above,tail⟩ := List.pairwise_cons.mp asc
    have ab := above b List.mem_cons_self
    apply List.nodup_append.mpr
    refine ⟨List.nodup_range',ih b tail,?_⟩
    intro x hx y hy eq
    have left := List.mem_range'_1.mp hx
    obtain ⟨c,hc,cy,_⟩ := (membership m b t tail y).mp hy
    rcases List.mem_cons.mp hc with rfl|hc
    · omega
    · have := (List.pairwise_cons.mp tail).1 c hc
      omega

theorem count (m a : Nat) (t : List Nat) :
    (points m a t).length + m*(short m a t).length =
      m*(t.length+1) + (short m a t).sum := by
  induction t generalizing a with
  | nil => simp [points,short]
  | cons b t ih =>
    have h := ih b
    by_cases small : b-a<m
    · simp only [points,short,if_pos small,List.length_append,List.length_range',
        List.length_cons,List.sum_cons,Nat.mul_succ] at h ⊢
      omega
    · simp only [points,short,if_neg small,List.length_append,List.length_range',
        List.length_cons,Nat.mul_succ] at h ⊢
      omega

private def Steps (r : Nat → Nat) (a : Nat) : List Nat → Prop
  | [] => True
  | b::t => r b=r a+1 ∧ Steps r b t

private theorem shiftSteps {a : Nat} {t : List Nat} {r s : Nat → Nat}
    (steps : Steps r a t) (same : ∀x∈a::t,s x=r x+1) : Steps s a t := by
  induction t generalizing a with
  | nil => trivial
  | cons b t ih =>
    have left := same a List.mem_cons_self
    have right := same b (List.mem_cons_of_mem a List.mem_cons_self)
    exact ⟨by have := steps.1; omega, ih steps.2 (fun x hx => same x (List.mem_cons_of_mem a hx))⟩

private theorem indexSteps (a : Nat) (t : List Nat) (distinct : (a::t).Nodup) :
    Steps (fun x => (a::t).idxOf x) a t := by
  induction t generalizing a with
  | nil => trivial
  | cons b t ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have shift : ∀ x∈b::t, (a::b::t).idxOf x=(b::t).idxOf x+1 := by
      intro x hx
      have ne : a≠x := fun eq => fresh (eq ▸ hx)
      simp only [List.idxOf_cons,beq_false_of_ne ne,cond_false]
    exact ⟨by simpa using shift b List.mem_cons_self,shiftSteps (ih b nd) shift⟩

private theorem labels {m a : Nat} {t : List Nat} {r : Nat → Nat}
    (asc : (a::t).Pairwise (· < ·)) (steps : Steps r a t) {d : Nat} (hd : d∈short m a t) :
    ∃ x∈a::t, ∃ y∈a::t, x<y ∧ r y=r x+1 ∧ y=x+d ∧ a≤x := by
  induction t generalizing a with
  | nil => simp [short] at hd
  | cons b t ih =>
    have ⟨above,tail⟩ := List.pairwise_cons.mp asc
    have ab := above b List.mem_cons_self
    have lift (h : d∈short m b t) : ∃ x∈a::b::t, ∃ y∈a::b::t, x<y ∧ r y=r x+1 ∧ y=x+d ∧ a≤x := by
      obtain ⟨x,hx,y,hy,xy,st,dy,bx⟩ := ih tail steps.2 h
      exact ⟨x,List.mem_cons_of_mem a hx,y,List.mem_cons_of_mem a hy,xy,st,dy,by omega⟩
    by_cases small : b-a<m
    · simp only [short,if_pos small,List.mem_cons] at hd
      rcases hd with rfl|h
      · exact ⟨a,.head _,b,.tail _ (.head _),ab,steps.1,by omega,Nat.le_refl _⟩
      · exact lift h
    · exact lift (by simpa only [short,if_neg small] using hd)

private theorem noRepeated {P : Nat → Prop} {m a : Nat} {t : List Nat} {r : Nat → Nat}
    (old : Unique P) (inside : ∀x∈a::t,P x) (asc : (a::t).Pairwise (· < ·))
    (steps : Steps r a t) : (short m a t).Nodup := by
  induction t generalizing a with
  | nil => simp [short]
  | cons b t ih =>
    have ⟨above,tail⟩ := List.pairwise_cons.mp asc
    have ab := above b List.mem_cons_self
    have inc : ∀x∈b::t,P x := fun x hx => inside x (List.mem_cons_of_mem a hx)
    have nd := ih inc tail steps.2
    by_cases small : b-a<m
    · simp only [short,if_pos small,List.nodup_cons]
      refine ⟨?_,nd⟩
      intro duplicate
      obtain ⟨x,hx,y,hy,xy,_,dy,bx⟩ := labels tail steps.2 duplicate
      have pin := ((GapCharacterization.iff_unique_path P).mp old).1
        (inside a List.mem_cons_self) (inc b List.mem_cons_self) (inc x hx) (inc y hy)
        (Nat.ne_of_lt ab) (by omega)
      omega
    · simpa only [short,if_neg small] using nd

private theorem weight {P : Nat → Prop} (old : Unique P) (m a : Nat) (t : List Nat)
    (inside : ∀x∈a::t,P x) (asc : (a::t).Pairwise (· < ·)) :
    (short m a t).length*(short m a t).length≤(short m a t).sum := by
  let ds := short m a t
  let r x := (a::t).idxOf x
  let cmp (x y : Nat) := decide (y≤x)
  have steps := indexSteps a t (asc.imp (fun h => Nat.ne_of_lt h))
  have nd : ds.Nodup := noRepeated old inside asc steps
  have perm := List.mergeSort_perm ds cmp
  have nsort : (ds.mergeSort cmp).Nodup := perm.nodup_iff.mpr nd
  have weak := List.pairwise_mergeSort (le:=cmp) (by
    intro x y z h₁ h₂
    simp [cmp] at *
    omega) (by intro x y; simp [cmp]; omega) ds
  have desc : (ds.mergeSort cmp).Pairwise (· > ·) := (weak.and nsort).imp (by
    intro x y h
    obtain ⟨hg,hn⟩ := h
    change decide (y≤x)=true at hg
    have := of_decide_eq_true hg
    omega)
  have bound := RankedGapExpansion.actual (rank:=r) (M:=1) old _ desc (by
    intro d hd
    obtain ⟨x,hx,y,hy,xy,st,dy,_⟩ := labels asc steps (perm.mem_iff.mp hd)
    exact ⟨⟨x,y,inside x hx,inside y hy,st,by simpa only [Nat.one_mul] using dy⟩⟩)
  simpa only [perm.length_eq,perm.sum_nat] using bound

/-- A certificate for the number of distinct integer sums in the row plus [0,m).
Its exact loss is at most k(m−k), where k counts the consecutive gaps below m. -/
theorem expansion {P : Nat → Prop} (old : Unique P) (m a : Nat) (t : List Nat)
    (inside : ∀x∈a::t,P x) (asc : (a::t).Pairwise (· < ·)) :
    m*(t.length+1)+(short m a t).length*(short m a t).length ≤
      (points m a t).length+m*(short m a t).length := by
  have c := count m a t
  have w := weight old m a t inside asc
  omega

private theorem amgm_ordered (a b : Nat) (h : a≤b) : 2*(a*b)≤a*a+b*b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [Nat.mul_add,Nat.add_mul]
  have := Nat.mul_comm a c
  omega

private theorem amgm (a b : Nat) : 2*(a*b)≤a*a+b*b := by
  rcases Nat.le_total a b with h|h
  · exact amgm_ordered a b h
  · have := amgm_ordered b a h
    rw [Nat.mul_comm b a] at this
    omega

/-- Cardinality of the indicated set of distinct physical sums, with the optimal
floor(m²/4) absolute loss. The companion theorems identify every member and prove nodup. -/
theorem sharp {P : Nat → Prop} (old : Unique P) (m a : Nat) (t : List Nat)
    (inside : ∀x∈a::t,P x) (asc : (a::t).Pairwise (· < ·)) :
    m*(t.length+1) ≤ (points m a t).length+(m*m)/4 := by
  have e := expansion old m a t inside asc
  let k := (short m a t).length
  have square := amgm m (k+k)
  simp only [Nat.mul_add,Nat.add_mul] at square
  change m*(t.length+1)+k*k ≤ (points m a t).length + m*k at e
  omega

end Erdos41.IntervalUnionCertificate
#print axioms Erdos41.IntervalUnionCertificate.sharp
#print axioms Erdos41.IntervalUnionCertificate.membership
#print axioms Erdos41.IntervalUnionCertificate.distinct
#print axioms Erdos41.IntervalUnionCertificate.expansion
