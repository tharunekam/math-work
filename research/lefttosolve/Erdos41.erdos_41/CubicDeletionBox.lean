module
prelude
public import CubicDeletionCode

@[expose] public section
namespace Erdos41.CubicDeletionBox
open CrossingBoxes CrossingHorizon CrossingWindow CrossingLocalBudget CubicComparison CubicMiddleFibers CubicDeletionCode

noncomputable def pick {α : Type} (P : α → Prop) (xs : List α) : List α := by
  classical
  exact xs.filter (fun x => decide (P x))

theorem pick_mem {α : Type} {P : α → Prop} {xs : List α} {x : α} :
    x∈pick P xs ↔ x∈xs ∧ P x := by classical simp [pick]

theorem pick_nodup {α : Type} (P : α → Prop) {xs : List α} (nd : xs.Nodup) : (pick P xs).Nodup := by
  classical
  exact List.Pairwise.filter _ nd

def clear {α : Type} (P Q R : α → Prop) (x : α) := ¬P x ∧ ¬Q x ∧ ¬R x

theorem union_bound {α : Type} (P Q R : α → Prop) (xs : List α) :
    xs.length≤(pick (clear P Q R) xs).length+(pick P xs).length+
      (pick Q xs).length+(pick R xs).length := by
  classical
  induction xs with
  | nil => simp [pick]
  | cons x xs ih =>
    simp only [pick] at ih ⊢
    by_cases p : P x <;> by_cases q : Q x <;> by_cases r : R x <;>
      simp [List.filter_cons,p,q,r,clear] at * <;> omega

def clean (A : Nat → Prop) (bad : List Nat) (h m : Nat) (t : Triple) :=
  first m t∉bad ∧ second m t∉bad ∧ third A h m t∉bad

noncomputable def kept (A : Nat → Prop) (bad : List Nat) (h m r : Nat) :=
  pick (clean A bad h m) (box m r)

def cost (h : Nat) := 36*G h+3

theorem deletion (A : Nat → Prop) (bad : List Nat) {h m : Nat} (hp : 0<h) (mp : 0<m) (r : Nat) :
    m*m*r≤(kept A bad h m r).length+(cost h*bad.length)*(m*r) := by
  let xs := box m r
  let P := fun t : Triple => first m t∈bad
  let Q := fun t : Triple => second m t∈bad
  let R := fun t : Triple => third A h m t∈bad
  have bound := union_bound P Q R xs
  change xs.length≤(kept A bad h m r).length+(pick P xs).length+(pick Q xs).length+(pick R xs).length at bound
  have a := first_count bad m r (pick P xs) (pick_nodup _ (distinct_box _ _))
    (fun _ hz => (pick_mem.mp hz).1) (fun _ hz => (pick_mem.mp hz).2)
  have b := second_count bad m r (pick Q xs) (pick_nodup _ (distinct_box _ _))
    (fun _ hz => (pick_mem.mp hz).1) (fun _ hz => (pick_mem.mp hz).2)
  have c := third_count A bad hp mp r (pick R xs) (pick_nodup _ (distinct_box _ _))
    (fun _ hz => (pick_mem.mp hz).1) (fun _ hz => (pick_mem.mp hz).2)
  have total : bad.length*(m*r)+bad.length*(m*r)+bad.length*(m*(r*(36*G h+1)))=
      (cost h*bad.length)*(m*r) := by dsimp [cost]; grind only
  have len : xs.length=m*m*r := length_box m r
  omega

theorem coordinates (A : Nat → Prop) {h m r : Nat} (hp : 0<h) (mp : 0<m) (rm : r≤m)
    {t : Triple} (ht : t∈box m r) :
    (m≤first m t ∧ first m t≤7*m) ∧ (m≤second m t ∧ second m t≤7*m) ∧
      (m≤third A h m t ∧ third A h m t≤7*m) := by
  obtain ⟨a,b,s⟩ := t
  obtain ⟨am,bm,sr⟩ := mem_box.mp ht
  have cap := (bracket A hp mp am bm).2.1
  obtain ⟨_,past,_,_⟩ := crossing_span (D:=6) (inc A hp) (gaps A hp) (horizon A hp mp) mp rm am bm sr
  change 2*m+b<stop A h m a b+s at past
  change stop A h m a b≤6*m at cap
  change (m≤m+a ∧ m+a≤7*m) ∧ (m≤2*m+b ∧ 2*m+b≤7*m) ∧ (m≤stop A h m a b+s ∧ stop A h m a b+s≤7*m)
  omega

theorem members (A : Nat → Prop) (bad : List Nat) {h m r : Nat} (hp : 0<h) (mp : 0<m) (rm : r≤m)
    (sup : ∀i,m≤i → i≤7*m → i∉bad → A (sample A h i)) {t : Triple} (ht : t∈kept A bad h m r) :
    allThree A (record (sample A h) m t) := by
  obtain ⟨ht,p,q,r⟩ := pick_mem.mp ht
  obtain ⟨a,b,c⟩ := coordinates A hp mp rm ht
  exact ⟨sup _ a.1 a.2 p,sup _ b.1 b.2 q,sup _ c.1 c.2 r⟩

end Erdos41.CubicDeletionBox
#print axioms Erdos41.CubicDeletionBox.deletion
#print axioms Erdos41.CubicDeletionBox.members
