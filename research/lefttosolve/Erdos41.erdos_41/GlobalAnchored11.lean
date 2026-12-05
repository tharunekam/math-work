module
prelude
public import GlobalAnchored11Tree
public import GlobalRankUpper

@[expose] public section
namespace Erdos41.GlobalAnchored11

/-- With the necessary equality coordinate fixed, the only eleven-term B₃
row under the sharp candidate ratio is the explicitly certified upper row. -/
theorem specified (f : Fin 11 → Nat) (first : f 0=0) (eighth : f ⟨7,by decide⟩=238)
    (strict : ∀i j,i<j → f i<f j) (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,256*f i≤119*(i.val+1)^3) : List.ofFn f=GlobalRankUpper.row11 := by
  have lim (i : Fin 11) : f i≤119*(i.val+1)^3/256 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<256)).mpr
    simpa only [Nat.mul_comm 256] using bounds i
  have ceiling : ∀i : Fin 11, 119*(i.val+1)^3/256≤618 := by decide
  exact FrontierAnchoredPath.indexed (fun i => 119*i^3/256) 618 238 10 ⟨7,by decide⟩
    _ rfl GlobalAnchored11Certificate.node_0 f first eighth strict hb
    (fun i => Nat.le_trans (lim i) (ceiling i)) lim

/-- Under the attained 119/256 cap the first coordinate is forced already
by its own deadline. Equality at the eighth coordinate therefore determines
the whole sequence without any prescribed initial value. -/
theorem eighth_iff (f : Fin 11 → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,256*f i≤119*(i.val+1)^3) :
    f ⟨7,by decide⟩=238 ↔ List.ofFn f=GlobalRankUpper.row11 := by
  constructor
  · intro eighth
    have b : 256*f 0≤119 := bounds 0
    exact specified f (by omega) eighth strict hb bounds
  · intro row
    have coordinate := congrArg (fun r : List Nat => r[7]?) row
    simpa [GlobalRankUpper.row11] using coordinate

end Erdos41.GlobalAnchored11
#print axioms Erdos41.GlobalAnchored11.specified
#print axioms Erdos41.GlobalAnchored11.eighth_iff
