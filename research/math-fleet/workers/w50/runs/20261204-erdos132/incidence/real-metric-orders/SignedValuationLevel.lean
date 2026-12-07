import Mathlib

/-! A single valuation level partition, with generic point, parent, residue and
physical-label types. All counts are for a finite configuration. -/

open scoped Classical

namespace Erdos132.SignedValuationLevel
open Finset
variable {I P k D : Type*} [AddCommGroup k]

noncomputable def child (S : Finset I) (parent : I → P) (digit : I → k) (p : P) (a : k) :
    Finset I := by classical exact S.filter (fun x => parent x=p ∧ digit x=a)

noncomputable def bank (S : Finset I) (parent : I → P) (digit : I → k) (δ : k) (x : I) :
    Finset I := by
  classical
  exact S.filter (fun y => parent y=parent x ∧ (digit y-digit x=δ ∨ digit y-digit x= -δ))

theorem signed_neighbors (S : Finset I) (parent : I → P) (digit : I → k) (δ : k) (x : I)
    (b : ℕ) (cap : ∀ p a,(child S parent digit p a).card≤b) :
    (bank S parent digit δ x).card≤2*b := by
  classical
  have sub : bank S parent digit δ x ⊆
      child S parent digit (parent x) (digit x+δ) ∪ child S parent digit (parent x) (digit x-δ) := by
    intro y hy
    obtain ⟨mem,par,edge⟩ := mem_filter.mp hy
    rcases edge with pos|neg
    · apply mem_union_left
      apply mem_filter.mpr
      exact ⟨mem,par,by rw [sub_eq_iff_eq_add] at pos; simpa only [add_comm] using pos⟩
    · apply mem_union_right
      apply mem_filter.mpr
      exact ⟨mem,par,by rw [sub_eq_iff_eq_add] at neg; simpa only [sub_eq_add_neg,add_comm] using neg⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ _ := card_union_le _ _
    _ ≤ 2*b := by have a := cap (parent x) (digit x+δ); have c := cap (parent x) (digit x-δ); omega

noncomputable def neighbors (S : Finset I) (color : I → I → D) (d : D) (x : I) : Finset I := by
  classical exact S.filter (fun y => y≠x ∧ color x y=d)

/-- If all edges of the color share a signed bank, at most b*n unordered
edges have that color whenever every residue child has size at most b. -/
theorem multiplicity_le (S : Finset I) (color : I→I→D) (d : D) (parent : I→P) (digit : I→k)
    (δ : k) (b : ℕ) (cap : ∀ p a,(child S parent digit p a).card≤b)
    (signed : ∀ x∈S,∀ y∈S,y≠x → color x y=d →
      parent y=parent x ∧ (digit y-digit x=δ ∨ digit y-digit x= -δ))
    (m : ℕ) (double_count : 2*m=∑x∈S,(neighbors S color d x).card) : m≤b*S.card := by
  classical
  have each (x : I) (hx : x∈S) : (neighbors S color d x).card≤2*b := by
    apply le_trans (card_le_card (t:=bank S parent digit δ x) ?_) (signed_neighbors S parent digit δ x b cap)
    intro y hy
    obtain ⟨mem,ne,co⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem,signed x hx y mem ne co⟩
  have total : 2*m≤∑_x∈S,2*b := by rw [double_count]; exact Finset.sum_le_sum each
  have constant : (∑_x∈S,2*b)=2*(b*S.card) := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
  rw [constant] at total
  omega

/-- At the deepest actual grade the parent and digit jointly distinguish all sites. -/
theorem deepest_rare (S : Finset I) (color : I→I→D) (d : D)
    (parent : I→P) (digit : I→k) (δ : k)
    (separated : ∀ x∈S,∀ y∈S,parent x=parent y → digit x=digit y → x=y)
    (signed : ∀ x∈S,∀ y∈S,y≠x → color x y=d →
      parent y=parent x ∧ (digit y-digit x=δ ∨ digit y-digit x= -δ))
    (m : ℕ) (double_count : 2*m=∑x∈S,(neighbors S color d x).card) : m≤S.card := by
  have cap (p : P) (a : k) : (child S parent digit p a).card≤1 := by
    classical
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨mx,px,dx⟩ := mem_filter.mp hx
    obtain ⟨my,py,dy⟩ := mem_filter.mp hy
    exact separated x mx y my (px.trans py.symm) (dx.trans dy.symm)
  simpa using multiplicity_le S color d parent digit δ 1 cap signed m double_count

noncomputable def orbit (δ a : k) : Finset k := by classical exact {a,a+δ,a-δ}

theorem orbit_card (δ a : k) : (orbit δ a).card≤3 := by
  classical
  unfold orbit
  have outer := card_insert_le a ({a+δ,a-δ} : Finset k)
  have inner := card_insert_le (a+δ) ({a-δ} : Finset k)
  simp only [card_singleton] at inner
  omega

theorem same_orbit (δ : k) (three : δ+δ+δ=0) (a b : k) :
    orbit δ a=orbit δ b ↔ b=a ∨ b-a=δ ∨ b-a= -δ := by
  classical
  have plus : a+δ+δ=a-δ := by
    calc
      _ = (a-δ)+(δ+δ+δ) := by abel
      _ = _ := by rw [three,add_zero]
  have minus : a-δ-δ=a+δ := by
    calc
      _ = (a+δ)-(δ+δ+δ) := by abel
      _ = _ := by rw [three,sub_zero]
  have pos : orbit δ a=orbit δ (a+δ) := by
    ext y
    simp only [orbit,mem_insert,mem_singleton,plus,add_sub_cancel_right]
    tauto
  have neg : orbit δ a=orbit δ (a-δ) := by
    ext y
    simp only [orbit,mem_insert,mem_singleton,minus,sub_add_cancel]
    tauto
  constructor
  · intro eq
    have m : b∈orbit δ a := by rw [eq]; simp [orbit]
    simp only [orbit,mem_insert,mem_singleton] at m
    rcases m with h|h|h
    · exact .inl h
    · right; left; rw [h]; abel
    · right; right; rw [h]; abel
  · rintro (h|h|h)
    · rw [h]
    · have e : b=a+δ := by rw [sub_eq_iff_eq_add] at h; simpa only [add_comm] using h
      simpa only [e] using pos
    · have e : b=a-δ := by rw [sub_eq_iff_eq_add] at h; simpa only [sub_eq_add_neg,add_comm] using h
      simpa only [e] using neg

noncomputable def subparent (parent : I→P) (digit : I→k) (δ : k) (x : I) :
    P×Finset k := (parent x,orbit δ (digit x))

/-- Splitting each parent into additive three-point cosets keeps precisely the
chosen signed bank among different digits, also in fields larger than F3. -/
theorem subparent_edges (parent : I→P) (digit : I→k) (δ : k) (three : δ+δ+δ=0)
    (x y : I) (diff : digit y≠digit x) :
    subparent parent digit δ x=subparent parent digit δ y ↔
      parent x=parent y ∧ (digit y-digit x=δ ∨ digit y-digit x= -δ) := by
  simp only [subparent,Prod.mk.injEq,same_orbit δ three,diff,false_or]

theorem subparent_digits (S : Finset I) (parent : I→P) (digit : I→k) (δ : k) (a : I) :
    ((S.filter (fun x => subparent parent digit δ x=subparent parent digit δ a)).image digit).card≤3 := by
  classical
  apply le_trans (Finset.card_le_card (t:=orbit δ (digit a)) ?_) (orbit_card δ (digit a))
  intro e he
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp he
  have eq := congrArg Prod.snd (Finset.mem_filter.mp hx).2
  change orbit δ (digit x)=orbit δ (digit a) at eq
  rw [←eq]
  simp [orbit]

end Erdos132.SignedValuationLevel

#print axioms Erdos132.SignedValuationLevel.multiplicity_le
#print axioms Erdos132.SignedValuationLevel.deepest_rare
#print axioms Erdos132.SignedValuationLevel.subparent_edges
#print axioms Erdos132.SignedValuationLevel.subparent_digits
