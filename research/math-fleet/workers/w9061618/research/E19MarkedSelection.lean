import E19MaskDisjoint

namespace E19MarkedSelection
open E19Select E19MaskKey E19MaskDisjoint

/-- Select the unique available representative of each old-point incidence
signature met by the new line. -/
noncomputable def marked (rows : List Nat) (mask : Nat) (available : List Site) : List Site := by
  classical
  exact available.filter (fun a => decide (∃ x, mask.testBit x = true ∧ key x rows = a.1))

theorem marked_mem (rows : List Nat) (mask : Nat) (available : List Site) (a : Site) :
    a ∈ marked rows mask available ↔
      a ∈ available ∧ ∃ x, mask.testBit x = true ∧ key x rows = a.1 := by
  classical
  simp only [marked,List.mem_filter,decide_eq_true_eq]

private theorem entry_eq (rows : List Nat) {x y : Nat} (same : key x rows = key y rows)
    (i : Nat) : entry rows i x = entry rows i y := by
  simpa only [bit_key] using congrArg (fun k : Nat => k.testBit i) same

/-- Geometric linearity forces the complete representative subsequence to
survive every bitwise-disjointness test in the numeric extension generator. -/
theorem visited (rows : List Nat) (mask : Nat) (available : List Site)
    (valid : ∀ a ∈ available, a.1 = key a.2 rows)
    (separate : available.Pairwise (fun a b => a.1 ≠ b.1))
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      entry rows i x = true → entry rows i y = true → x = y) :
    marked rows mask available ∈ select 0 available := by
  classical
  let chosen := marked rows mask available
  have sub : chosen.Sublist available := List.filter_sublist
  have good (a) (ha : a ∈ chosen) := valid a (sub.subset ha)
  apply (chosen_spec rows available chosen good).mpr
  refine ⟨sub,(separate.sublist sub).imp_of_mem ?_⟩
  intro a b ha hb distinct i holdsB
  apply Bool.eq_false_iff.mpr
  intro holdsA
  obtain ⟨_,x,hx,kx⟩ := (marked_mem rows mask available a).mp ha
  obtain ⟨_,y,hy,ky⟩ := (marked_mem rows mask available b).mp hb
  have ex := entry_eq rows (kx.trans (good a ha)) i
  have ey := entry_eq rows (ky.trans (good b hb)) i
  have same := linear i x y hx hy (ex.trans holdsA) (ey.trans holdsB)
  exact distinct (kx.symm.trans ((congrArg (fun z => key z rows) same).trans ky))

/-- If each used signature has a listed representative, the selected points
have exactly the normalized occupied signatures of the new line. -/
theorem representative_sites (rows : List Nat) (mask : Nat) (available : List Site)
    (rep : Nat → Nat)
    (listed : ∀ x, (∃ i, entry rows i x = true) → (key x rows,rep (key x rows)) ∈ available)
    (assigned : ∀ a ∈ available, a.2 = rep a.1)
    (occupied : ∀ a ∈ available, ∃ i, a.1.testBit i = true) (y : Nat) :
    y ∈ (marked rows mask available).map Prod.snd ↔
      ∃ x, mask.testBit x = true ∧ (∃ i, entry rows i x = true) ∧ rep (key x rows) = y := by
  constructor
  · intro hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    obtain ⟨inList,x,hx,hk⟩ := (marked_mem rows mask available a).mp ha
    obtain ⟨i,hi⟩ := occupied a inList
    have incident : entry rows i x = true := by rw [← bit_key,hk]; exact hi
    exact ⟨x,hx,⟨i,incident⟩, (congrArg rep hk).trans (assigned a inList).symm⟩
  · rintro ⟨x,hx,used,rfl⟩
    exact List.mem_map.mpr ⟨(key x rows,rep (key x rows)),
      (marked_mem rows mask available _).mpr ⟨listed x used,x,hx,rfl⟩,rfl⟩

end E19MarkedSelection
#print axioms E19MarkedSelection.visited
#print axioms E19MarkedSelection.representative_sites
