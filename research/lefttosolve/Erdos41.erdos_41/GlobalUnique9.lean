module
prelude
public import GlobalRank9Value
public import GlobalUnique9Tree

@[expose] public section
namespace Erdos41.GlobalRank9

/-- The nine-term minimizer is unique among all strictly increasing B₃ rows,
including rows for which no first entry was prescribed. -/
theorem unique (f : Fin 9 → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,729*f i≤278*(i.val+1)^3) :
    List.ofFn f=row := by
  have start := (endpoints f strict hb bounds).1
  have fit (i : Fin 9) : f i≤278*(i.val+1)^3/729 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<729)).mpr
    simpa only [Nat.mul_comm 729] using bounds i
  exact FrontierUniquePath.indexed 278 (fun i => 278*i^3/729) 8 _ rfl
    GlobalUnique9Certificate.certificate (by decide) f start strict hb fit

end Erdos41.GlobalRank9
#print axioms Erdos41.GlobalRank9.unique
