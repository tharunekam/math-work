import E19RepresentativeTable
import E19NumericalCapture
import Init.Data.List.Count

namespace E19AutomaticExtension
open E19MaskKey E19Select E19GeometricExtension E19RepresentativeTable

def points (mask : Nat) : List Nat := (List.range 12).filter (fun x => mask.testBit x)
def occupied (rows : List Nat) (x : Nat) : Bool := key x rows != 0
def oldPoints (rows : List Nat) (mask : Nat) := (points mask).filter (occupied rows)
def fresh (rows : List Nat) (mask : Nat) := (points mask).filter (fun x => !(occupied rows x))

theorem point_spec {mask x : Nat} (bound : mask < 2^12) :
    x ∈ points mask ↔ mask.testBit x = true := by
  rw [points,List.mem_filter]
  refine ⟨And.right,fun hx => ⟨List.mem_range.mpr ?_,hx⟩⟩
  apply Nat.lt_of_not_ge
  intro high
  have bit := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right Nat.zero_lt_two high))
  exact Bool.noConfusion (bit.symm.trans hx)

theorem fresh_spec (rows : List Nat) {mask : Nat} (bound : mask < 2^12) (x : Nat) :
    x ∈ fresh rows mask ↔ mask.testBit x = true ∧ ∀ i, ¬old rows i x := by
  simp only [fresh,List.mem_filter,point_spec bound,occupied]
  have iff := nonempty rows x
  simp only [Bool.not_eq_true']
  constructor
  · rintro ⟨hx,hzero⟩
    refine ⟨hx,fun i hi => ?_⟩
    have occupiedBit : (key x rows != 0) = true := bne_iff_ne.mpr (iff.mpr ⟨i,hi⟩)
    exact Bool.noConfusion (hzero.symm.trans occupiedBit)
  · rintro ⟨hx,h⟩
    refine ⟨hx,Bool.eq_false_iff.mpr ?_⟩
    intro hb
    obtain ⟨i,hi⟩ := iff.mp (bne_iff_ne.mp hb)
    exact h i hi

private theorem old_spec (rows : List Nat) {mask : Nat} (bound : mask < 2^12) (x : Nat) :
    x ∈ oldPoints rows mask ↔ mask.testBit x = true ∧ key x rows ≠ 0 := by
  simp [oldPoints,occupied,point_spec bound]

theorem size_eq (rows : List Nat) {mask width : Nat} (bound : mask < 2^12)
    (small : ∀ m ∈ rows, m < 2^width)
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      old rows i x → old rows i y → x = y) :
    (points mask).length =
      (E19MarkedSelection.marked rows mask (table rows width)).length + (fresh rows mask).length := by
  let chosen := E19MarkedSelection.marked rows mask (table rows width)
  let oldList := oldPoints rows mask
  have pointND : (points mask).Nodup := List.nodup_range.sublist List.filter_sublist
  have oldND : oldList.Nodup := pointND.sublist List.filter_sublist
  have chosenND : (chosen.map Prod.fst).Nodup :=
    List.pairwise_map.mpr ((separate rows width).sublist List.filter_sublist)
  have classND : (oldList.map (fun x => key x rows)).Nodup := by
    apply List.pairwise_map.mpr
    apply oldND.imp_of_mem
    intro x y hx hy different same
    obtain ⟨sx,nz⟩ := (old_spec rows bound x).mp hx
    obtain ⟨sy,_⟩ := (old_spec rows bound y).mp hy
    obtain ⟨i,ox⟩ := (nonempty rows x).mp nz
    have hxbit : (key x rows).testBit i = true := (bit_key rows i x).trans ox
    have oy : old rows i y := (bit_key rows i y).symm.trans (same ▸ hxbit)
    exact different (linear i x y sx sy ox oy)
  have perm : (oldList.map (fun x => key x rows)).Perm (chosen.map Prod.fst) := by
    apply (List.perm_ext_iff_of_nodup classND chosenND).mpr
    intro k
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
      obtain ⟨sx,nz⟩ := (old_spec rows bound x).mp hx
      have ha := listed rows width small x ((nonempty rows x).mp nz)
      exact List.mem_map.mpr ⟨_,(E19MarkedSelection.marked_mem _ _ _ _).mpr ⟨ha,x,sx,rfl⟩,rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨listedA,x,sx,hk⟩ := (E19MarkedSelection.marked_mem _ _ _ _).mp ha
      obtain ⟨_,_,i,used⟩ := table_entry _ _ a listedA
      have bit : (key x rows).testBit i = true := hk ▸ used
      have usedX : old rows i x := (bit_key rows i x).symm.trans bit
      exact List.mem_map.mpr ⟨x,(old_spec rows bound x).mpr ⟨sx,(nonempty rows x).mpr ⟨i,usedX⟩⟩,hk⟩
  have equal : oldList.length = chosen.length := by simpa using perm.length_eq
  have partition := List.length_eq_countP_add_countP (occupied rows) (l := points mask)
  change (points mask).length = chosen.length + (fresh rows mask).length
  rw [← equal]
  simpa [oldList,oldPoints,fresh,List.countP_eq_length_filter] using partition

theorem complete (rows : List Nat) (mask width minimum cost : Nat)
    (small : ∀ m ∈ rows, m < 2^width) (bound : mask < 2^12)
    (packed : ∀ x < width, key x rows ≠ 0) (widthLimit : width ≤ 12)
    (linear : ∀ i x y, mask.testBit x = true → mask.testBit y = true →
      old rows i x → old rows i y → x = y)
    (minSize : minimum ≤ (points mask).length) (maxSize : (points mask).length < 6)
    (budget : cost + ((points mask).length * ((points mask).length - 1) / 2 - 1) ≤ 23) :
    ∃ m ∈ extensions (table rows width) width minimum cost,
      E19Unordered.Equivalent 12 (mask :: rows) (m :: rows) := by
  have pointND : (points mask).Nodup := List.nodup_range.sublist List.filter_sublist
  have freshND : (fresh rows mask).Nodup := pointND.sublist List.filter_sublist
  have fits : width + (fresh rows mask).length ≤ 12 := by
    have inc : fresh rows mask ⊆ List.range' width (12-width) := by
      intro x hx
      have px := (List.mem_filter.mp hx).1
      have limit := List.mem_range.mp (List.mem_filter.mp px).1
      have absent := ((fresh_spec rows bound x).mp hx).2
      have above : width ≤ x := Nat.le_of_not_gt (fun low => by
        obtain ⟨i,hi⟩ := (nonempty rows x).mp (packed x low)
        exact absent i hi)
      exact List.mem_range'_1.mpr ⟨above,by omega⟩
    have len := freshND.length_le_of_subset inc
    simp only [List.length_range'] at len
    omega
  exact E19NumericalCapture.capture_from_keys rows mask width (points mask).length minimum cost
    (table rows width) (fresh rows mask) (site rows width)
    (fun a h => (table_entry _ _ a h).1) (separate _ _) (listed _ _ small)
    (fun a h => (table_entry _ _ a h).2.1) (fun a h => (table_entry _ _ a h).2.2)
    (site_key _ _ small) linear freshND (fresh_spec _ bound) (size_eq _ bound small linear)
    small bound minSize maxSize fits budget

end E19AutomaticExtension
#print axioms E19AutomaticExtension.size_eq
#print axioms E19AutomaticExtension.complete
