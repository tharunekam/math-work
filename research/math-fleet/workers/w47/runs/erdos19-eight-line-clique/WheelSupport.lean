import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

namespace Erdos19.EightLines

open scoped BigOperators

variable {V : Type*} [DecidableEq V]

private theorem two_mem {s : Finset V} {a b : V}
    (ha : a ∈ s) (hb : b ∈ s) (ab : a ≠ b) : 2 ≤ s.card := by
  have sub : ({a,b} : Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h|h <;> subst x <;> assumption
  simpa [ab] using Finset.card_le_card sub

private theorem three_mem {s : Finset V} {a b c : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 3 ≤ s.card := by
  have sub : ({a,b,c} : Finset V) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h|h|h <;> subst x <;> assumption
  simpa [ab,ac,bc] using Finset.card_le_card sub

/-- Even if nonneighbors of the cycle have coincident representatives, the
five consecutive inequalities force at least three distinct points. -/
private theorem odd_witnesses {s : Finset V} {a b c d e : V}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (he : e ∈ s)
    (ab : a ≠ b) (bc : b ≠ c) (cd : c ≠ d) (de : d ≠ e) (ea : e ≠ a) :
    3 ≤ s.card := by
  by_contra small
  have dich (x : V) (hx : x ∈ s) : x=a ∨ x=b := by
    by_cases hxa : x=a
    · exact Or.inl hxa
    by_cases hxb : x=b
    · exact Or.inr hxb
    have impossible := three_mem ha hb hx ab hxa.symm hxb.symm
    omega
  have ca : c=a := (dich c hc).resolve_right bc.symm
  have db : d=b := (dich d hd).resolve_left (fun da => cd (ca.trans da.symm))
  exact ea ((dich e he).resolve_right (fun eb => de (db.trans eb.symm)))

/-- Five ordered rim lines. Consecutive lines intersect and all diagonals
are disjoint. An outside line meeting the rim need not meet it only once. -/
structure Rim (V : Type*) [DecidableEq V] where
  a : Finset V
  b : Finset V
  c : Finset V
  d : Finset V
  e : Finset V
  ab : (a ∩ b).Nonempty
  bc : (b ∩ c).Nonempty
  cd : (c ∩ d).Nonempty
  de : (d ∩ e).Nonempty
  ea : (e ∩ a).Nonempty
  ac : Disjoint a c
  ce : Disjoint c e
  eb : Disjoint e b
  bd : Disjoint b d
  da : Disjoint d a

def Rim.support (R : Rim V) := R.a ∪ R.b ∪ R.c ∪ R.d ∪ R.e

def Rim.incidences (R : Rim V) := R.a.card+R.b.card+R.c.card+R.d.card+R.e.card

def Rim.Meets (R : Rim V) (h : Finset V) : Prop :=
  (h ∩ R.a).Nonempty ∧ (h ∩ R.b).Nonempty ∧ (h ∩ R.c).Nonempty ∧
  (h ∩ R.d).Nonempty ∧ (h ∩ R.e).Nonempty

private theorem union_save (s t : Finset V) {k : ℕ} (h : k ≤ (s ∩ t).card) :
    (s ∪ t).card+k ≤ s.card+t.card := by
  have identity := Finset.card_union_add_card_inter s t
  omega

theorem Rim.support_bound (R : Rim V) : R.support.card+5 ≤ R.incidences := by
  obtain ⟨y,hy⟩:=R.bc
  obtain ⟨z,hz⟩:=R.cd
  obtain ⟨t,ht⟩:=R.de
  obtain ⟨u,hu⟩:=R.ea
  rcases Finset.mem_inter.mp hy with ⟨yb,yc⟩
  rcases Finset.mem_inter.mp hz with ⟨zc,zd⟩
  rcases Finset.mem_inter.mp ht with ⟨td,te⟩
  rcases Finset.mem_inter.mp hu with ⟨ue,ua⟩
  have first := union_save R.a R.b (k:=1) (Finset.card_pos.mpr R.ab)
  have second := union_save (R.a∪R.b) R.c (k:=1) (Finset.card_pos.mpr
    ⟨y,Finset.mem_inter.mpr ⟨Finset.mem_union_right _ yb,yc⟩⟩)
  have third := union_save (R.a∪R.b∪R.c) R.d (k:=1) (Finset.card_pos.mpr
    ⟨z,Finset.mem_inter.mpr ⟨Finset.mem_union_right _ zc,zd⟩⟩)
  have diff : t ≠ u := by
    rintro rfl
    exact (Finset.disjoint_left.mp R.da) td ua
  have tlast : t ∈ (R.a∪R.b∪R.c∪R.d)∩R.e :=
    Finset.mem_inter.mpr ⟨Finset.mem_union_right _ td,te⟩
  have ulast : u ∈ (R.a∪R.b∪R.c∪R.d)∩R.e := by
    simp only [Finset.mem_inter,Finset.mem_union]
    exact ⟨Or.inl (Or.inl (Or.inl ua)),ue⟩
  have last := union_save (R.a∪R.b∪R.c∪R.d) R.e (two_mem tlast ulast diff)
  unfold Rim.support Rim.incidences
  omega

theorem Rim.hub_overlap (R : Rim V) (h : Finset V) (meets : R.Meets h) :
    3 ≤ (R.support ∩ h).card := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,⟨e,he⟩⟩:=meets
  rcases Finset.mem_inter.mp ha with ⟨ah,aa⟩
  rcases Finset.mem_inter.mp hb with ⟨bh,bb⟩
  rcases Finset.mem_inter.mp hc with ⟨ch,cc⟩
  rcases Finset.mem_inter.mp hd with ⟨dh,dd⟩
  rcases Finset.mem_inter.mp he with ⟨eh,ee⟩
  have sa : a ∈ R.support ∩ h := by simp [Rim.support,ah,aa]
  have sb : b ∈ R.support ∩ h := by simp [Rim.support,bh,bb]
  have sc : c ∈ R.support ∩ h := by simp [Rim.support,ch,cc]
  have sd : d ∈ R.support ∩ h := by simp [Rim.support,dh,dd]
  have se : e ∈ R.support ∩ h := by simp [Rim.support,eh,ee]
  apply odd_witnesses sa sc se sb sd
  · rintro rfl
    exact (Finset.disjoint_left.mp R.ac) aa cc
  · rintro rfl
    exact (Finset.disjoint_left.mp R.ce) cc ee
  · rintro rfl
    exact (Finset.disjoint_left.mp R.eb) ee bb
  · rintro rfl
    exact (Finset.disjoint_left.mp R.bd) bb dd
  · rintro rfl
    exact (Finset.disjoint_left.mp R.da) dd aa

/-- The entire union has at most twelve points under the 26-incidence bound
forced by the Erdős 19 pair budget for eight large lines. -/
theorem wheel_support_at_most_twelve (R : Rim V) (h i j : Finset V)
    (hh : R.Meets h) (hi : R.Meets i) (hj : R.Meets j)
    (budget : R.incidences+h.card+i.card+j.card ≤ 26) :
    (R.support∪h∪i∪j).card ≤ 12 := by
  have rim := R.support_bound
  have first := union_save R.support h (R.hub_overlap h hh)
  have second := union_save (R.support∪h) i (k:=3) (by
    apply (R.hub_overlap i hi).trans (Finset.card_le_card ?_)
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨xa,xb⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ xa,xb⟩)
  have third := union_save (R.support∪h∪i) j (k:=3) (by
    apply (R.hub_overlap j hj).trans (Finset.card_le_card ?_)
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨xa,xb⟩
    exact Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ xa),xb⟩)
  omega

/-- The exact pair loss forces the incidence bound for eight large lines. -/
theorem eight_line_incidence_budget (S : Finset (Finset V)) (eight : S.card=8)
    (sizes : ∀ b ∈ S, 3 ≤ b.card ∧ b.card ≤ 5)
    (loss : (∑ b ∈ S, b.card.choose 2 - 1) ≤ 23) : (∑ b ∈ S, b.card) ≤ 26 := by
  have single (b : Finset V) (hb : b ∈ S) : 3*b.card ≤ (b.card.choose 2 - 1)+7 := by
    obtain ⟨lo,hi⟩ := sizes b hb
    have choices : b.card=3 ∨ b.card=4 ∨ b.card=5 := by omega
    rcases choices with h|h|h <;> rw [h] <;> decide
  have total : 3 * (∑ b ∈ S, b.card) ≤ (∑ b ∈ S, b.card.choose 2 - 1)+56 := by
    calc
      _ = ∑ b ∈ S, 3*b.card := Finset.mul_sum ..
      _ ≤ ∑ b ∈ S, ((b.card.choose 2 - 1)+7) := Finset.sum_le_sum single
      _ = _ := by simp [Finset.sum_add_distrib,eight]
  omega

#print axioms eight_line_incidence_budget

#print axioms wheel_support_at_most_twelve
end Erdos19.EightLines
