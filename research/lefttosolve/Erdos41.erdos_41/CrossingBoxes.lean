module
prelude
public import CubicWindowPacking

@[expose] public section
namespace Erdos41.CrossingBoxes

/-- Tag a list of fibers with their indices. Distinct tags preserve
disjointness of the component lists. -/
noncomputable def family {α β : Type} (xs : List α) (ys : α → List β) : List (α × β) :=
  xs.flatMap (fun x => (ys x).map (fun y => (x,y)))

theorem mem_family {α β : Type} {xs : List α} {ys : α → List β} {x : α} {y : β} :
    (x,y)∈family xs ys ↔ x∈xs ∧ y∈ys x := by
  constructor
  · intro h
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp h
    obtain ⟨b,hb,same⟩ := List.mem_map.mp hp
    cases same
    exact ⟨ha,hb⟩
  · rintro ⟨hx,hy⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem distinct_family {α β : Type} {xs : List α} {ys : α → List β}
    (hx : xs.Nodup) (hy : ∀x∈xs,(ys x).Nodup) : (family xs ys).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro x mem
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ (hy x mem)
    intro a b _ _ ne eq
    exact ne (congrArg Prod.snd eq)
  · apply List.Pairwise.imp_of_mem _ hx
    intro x y _ _ ne a ha b hb same
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hb
    exact ne (congrArg Prod.fst same)

theorem length_family {α β : Type} (xs : List α) (ys : α → List β) (n : Nat)
    (h : ∀x∈xs,(ys x).length=n) : (family xs ys).length=xs.length*n := by
  induction xs with
  | nil => simp [family]
  | cons x xs ih =>
    change (((ys x).map (fun y => (x,y))) ++ family xs ys).length=(xs.length+1)*n
    rw [List.length_append,List.length_map,h x List.mem_cons_self,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha)),Nat.add_mul,Nat.one_mul,Nat.add_comm]

abbrev Triple := Nat × (Nat × Nat)
abbrev Ticket := Nat × Triple

noncomputable def box (m r : Nat) : List Triple :=
  family (List.range m) (fun _ => family (List.range m) (fun _ => List.range r))

theorem mem_box {m r a b s : Nat} : (a,b,s)∈box m r ↔ a<m ∧ b<m ∧ s<r := by
  simp only [box,mem_family,List.mem_range]

theorem distinct_box (m r : Nat) : (box m r).Nodup :=
  distinct_family List.nodup_range (fun _ _ => distinct_family List.nodup_range (fun _ _ => List.nodup_range))

theorem length_box (m r : Nat) : (box m r).length=m*m*r := by
  have inside : (family (List.range m) (fun _ => List.range r)).length=m*r := by
    simpa only [List.length_range] using
      length_family (List.range m) (fun _ => List.range r) r (fun _ _ => List.length_range)
  simpa only [box,List.length_range,Nat.mul_assoc] using
    length_family (List.range m) (fun _ => family (List.range m) (fun _ => List.range r)) (m*r) (fun _ _ => inside)

noncomputable def catalog (L : Nat) (m r : Nat → Nat) : List Ticket :=
  family (List.range L) (fun j => box (m j) (r j))

theorem mem_catalog {L j a b s : Nat} {m r : Nat → Nat} :
    (j,a,b,s)∈catalog L m r ↔ j<L ∧ a<m j ∧ b<m j ∧ s<r j := by
  simp only [catalog,mem_family,List.mem_range,mem_box]

theorem distinct_catalog (L : Nat) (m r : Nat → Nat) : (catalog L m r).Nodup :=
  distinct_family List.nodup_range (fun j _ => distinct_box (m j) (r j))

theorem length_catalog (L n : Nat) (m r : Nat → Nat) (const : ∀j,j<L → m j*m j*r j=n) :
    (catalog L m r).length=L*n := by
  simpa only [catalog,List.length_range] using
    length_family (List.range L) (fun j => box (m j) (r j)) n
      (fun j hj => (length_box (m j) (r j)).trans (const j (List.mem_range.mp hj)))

end Erdos41.CrossingBoxes
#print axioms Erdos41.CrossingBoxes.distinct_catalog
#print axioms Erdos41.CrossingBoxes.length_catalog
