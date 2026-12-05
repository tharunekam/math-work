import RegionSemantic

/-! Split a real geometric region by the least red member of the next consecutive seventeen cells. -/
namespace Green17FirstZero.Region
open Green17Embed12.Catalogue

def CoversRegion (catalogue : List (List Nat)) (known : List Nat) : Prop :=
  ∀g : Nat → Bool,Local g → Green17FirstZero.population g 139=12 → g 138=false →
    Prefix g known → ∃p∈catalogue,Identifies g p

theorem merge_next (catalogue : List (List Nat)) (known : List Nat) (last : Nat)
    (whereLast : known.getLast?.getD 0=last) (room : last+17<139)
    (ordered : ∀i∈known,i≤last)
    (children : ∀j : Nat,last<j → j≤last+17 → CoversRegion catalogue (known++[j])) :
    CoversRegion catalogue known := by
  classical
  intro g loc population tail front
  obtain ⟨t,th,bit⟩:=loc.hit (last+1) 1 (by decide) (by omega)
  have ex : ∃j : Nat,last<j ∧ j≤last+17 ∧ g j=true :=
    ⟨last+1+t,by omega,by omega,by simpa using bit⟩
  let picked:=Nat.find ex
  obtain ⟨strict,within,red⟩:=Nat.find_spec ex
  apply children picked strict within g loc population tail
  intro i il
  have bound : i≤picked := by simpa using il
  by_cases inside : i≤last
  · have apart : i≠picked:=by omega
    have h:=front i (by simpa [whereLast] using inside)
    simpa [apart] using h
  have outside : i∉known := fun hi=>inside (ordered i hi)
  by_cases chosen : i=picked
  · subst i
    simpa using red
  have zero : g i=false := by
    cases e:g i with
    | false => rfl
    | true =>
      have minimal:=Nat.find_min' ex (m:=i) ⟨by omega,by omega,e⟩
      change picked≤i at minimal
      omega
  simp [zero,outside,chosen]

theorem merge_first (catalogue : List (List Nat))
    (children : ∀j : Nat,j≤16 → CoversRegion catalogue [j]) :
    ∀g : Nat → Bool,Local g → Green17FirstZero.population g 139=12 → g 138=false →
      ∃p∈catalogue,Identifies g p := by
  classical
  intro g loc population tail
  obtain ⟨t,th,bit⟩:=loc.hit 0 1 (by decide) (by decide)
  have ex : ∃j : Nat,j≤16 ∧ g j=true:=⟨t,by omega,by simpa using bit⟩
  let picked:=Nat.find ex
  obtain ⟨within,red⟩:=Nat.find_spec ex
  apply children picked within g loc population tail
  intro i fit
  have bound : i≤picked := by simpa using fit
  by_cases h : i=picked
  · subst i
    simpa using red
  have zero : g i=false := by
    cases e:g i with
    | false => rfl
    | true =>
      have minimal:=Nat.find_min' ex (m:=i) ⟨by omega,e⟩
      change picked≤i at minimal
      omega
  simp [h,zero]

#print axioms merge_next
#print axioms merge_first
end Green17FirstZero.Region
