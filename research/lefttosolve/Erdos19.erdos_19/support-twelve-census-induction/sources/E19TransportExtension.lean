import E19AutomaticExtension

namespace E19TransportExtension
open E19MaskKey E19Select E19Unordered E19GeometricExtension E19AutomaticExtension

/-- Permute the twelve usable vertices. Above index eleven all digits vanish. -/
def move (g : Nat → Nat) (mask : Nat) :=
  key 0 ((List.range 12).map fun y => if mask.testBit (g y) then 1 else 0)

theorem move_bound (g : Nat → Nat) (mask : Nat) : move g mask < 2^12 := by
  simpa [move] using E19Transpose.key_bound 0
    ((List.range 12).map fun y => if mask.testBit (g y) then 1 else 0)

private theorem inverse_fix {f g : Nat → Nat} (gf : ∀ x, g (f x) = x)
    (fix : ∀ x, 12 ≤ x → f x = x) {x : Nat} (high : 12 ≤ x) : g x = x := by
  simpa only [fix x high] using gf x

theorem move_bit {f g : Nat → Nat} (gf : ∀ x, g (f x) = x)
    (fix : ∀ x, 12 ≤ x → f x = x) {mask : Nat} (bound : mask < 2^12) (y : Nat) :
    (move g mask).testBit y = mask.testBit (g y) := by
  by_cases low : y < 12
  · rw [move,bit_key]
    have hi : y < ((List.range 12).map fun z => if mask.testBit (g z) then 1 else 0).length := by simpa
    simp only [entry,List.getElem?_eq_getElem hi,List.getElem_map,List.getElem_range,
      Option.map_some,Option.getD_some]
    cases mask.testBit (g y) <;> decide
  · have high := Nat.le_of_not_gt low
    rw [inverse_fix gf fix high]
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (move_bound g mask)
      (Nat.pow_le_pow_right Nat.zero_lt_two high))]
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound
      (Nat.pow_le_pow_right Nat.zero_lt_two high))).symm

theorem move_size {f g : Nat → Nat} (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x)
    (fix : ∀ x, 12 ≤ x → f x = x) {mask : Nat} (bound : mask < 2^12) :
    (points (move g mask)).length = (points mask).length := by
  have nd (n : Nat) : (points n).Nodup := List.nodup_range.sublist List.filter_sublist
  have mapped : ((points mask).map f).Nodup := List.pairwise_map.mpr ((nd mask).imp
    (fun diff h => diff ((gf _).symm.trans ((congrArg g h).trans (gf _)))))
  have perm : ((points mask).map f).Perm (points (move g mask)) := by
    apply (List.perm_ext_iff_of_nodup mapped (nd _)).mpr
    intro y
    rw [List.mem_map,point_spec (move_bound _ _),move_bit gf fix bound]
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [gf]
      exact (point_spec bound).mp hx
    · intro hy
      exact ⟨g y,(point_spec bound).mpr hy,fg y⟩
  simpa only [List.length_map] using perm.length_eq.symm

set_option maxHeartbeats 800000 in
/-- A representative of the previous layer suffices for the next layer.
Only the incidence and size of the original new line, the previous
representative's compact support, and the numerical row budget are inputs. -/
theorem step {original model : List Nat} {mask width minimum cost : Nat}
    (previous : Equivalent 12 original model) (bound : mask < 2^12)
    (small : ∀ m ∈ model, m < 2^width)
    (packed : ∀ x < width, key x model ≠ 0) (widthLimit : width ≤ 12)
    (linear : ∀ m ∈ original, ∀ x y, mask.testBit x = true → mask.testBit y = true →
      m.testBit x = true → m.testBit y = true → x = y)
    (minSize : minimum ≤ (points mask).length) (maxSize : (points mask).length < 6)
    (budget : cost + ((points mask).length * ((points mask).length - 1) / 2 - 1) ≤ 23) :
    ∃ n ∈ extensions (E19RepresentativeTable.table model width) width minimum cost,
      Equivalent 12 (mask :: original) (n :: model) := by
  obtain ⟨f,g,gf,fg,fix,toModel,fromModel⟩ := previous
  have same : sameIncidence f mask (move g mask) := by
    intro x
    rw [move_bit gf fix bound,gf]
  have addRows (left right : Nat) (pairing : sameIncidence f left right) :
      Equivalent 12 (left :: original) (right :: model) := by
    refine ⟨f,g,gf,fg,fix,?_,?_⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | tail
      · exact ⟨_,List.mem_cons_self,pairing⟩
      · obtain ⟨n,hn,pair⟩ := toModel m tail
        exact ⟨n,List.mem_cons_of_mem _ hn,pair⟩
    · intro n hn
      rcases List.mem_cons.mp hn with rfl | tail
      · exact ⟨_,List.mem_cons_self,pairing⟩
      · obtain ⟨m,hm,pair⟩ := fromModel n tail
        exact ⟨m,List.mem_cons_of_mem _ hm,pair⟩
  have extended := addRows mask (move g mask) same
  have movedLinear (i x y : Nat) (hx : (move g mask).testBit x = true)
      (hy : (move g mask).testBit y = true) (ox : old model i x) (oy : old model i y) : x = y := by
    cases row : model[i]? with
    | none => simp [old,entry,row] at ox
    | some n =>
      obtain ⟨m,hm,inc⟩ := fromModel n (List.mem_of_getElem? row)
      have nx : n.testBit x = true := by simpa [old,entry,row] using ox
      have ny : n.testBit y = true := by simpa [old,entry,row] using oy
      have mx : m.testBit (g x) = true := by simpa only [fg,nx] using inc (g x)
      have my : m.testBit (g y) = true := by simpa only [fg,ny] using inc (g y)
      have eq := linear m hm (g x) (g y) ((move_bit gf fix bound x).symm.trans hx)
        ((move_bit gf fix bound y).symm.trans hy) mx my
      exact (fg x).symm.trans ((congrArg f eq).trans (fg y))
  have count := move_size gf fg fix bound
  obtain ⟨n,hn,next⟩ := complete model (move g mask) width minimum cost small (move_bound _ _)
    packed widthLimit movedLinear (by rwa [count]) (by rwa [count]) (by rwa [count])
  exact ⟨n,hn,trans extended next⟩

end E19TransportExtension
#print axioms E19TransportExtension.move_size
#print axioms E19TransportExtension.step
