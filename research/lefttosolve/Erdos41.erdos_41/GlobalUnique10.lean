module
prelude
public import GlobalRank10Value
public import GlobalUnique10Tree

@[expose] public section
namespace Erdos41.GlobalRank10

/-- The ten-term minimizer is unique among all strictly increasing B₃ rows,
including rows for which no first entry was prescribed. -/
theorem unique (f : Fin 10 → Nat) (strict : ∀i j,i<j → f i<f j)
    (hb : PrefixTransplant.B3 (fun a => ∃i,f i=a))
    (bounds : ∀i,512*f i≤215*(i.val+1)^3) :
    List.ofFn f=row := by
  have start := (first_and_eighth f strict hb bounds).1
  have fit (i : Fin 10) : f i≤215*(i.val+1)^3/512 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<512)).mpr
    simpa only [Nat.mul_comm 512] using bounds i
  exact FrontierUniquePath.indexed 419 (fun i => 215*i^3/512) 9 _ rfl
    GlobalUnique10Certificate.certificate (by decide) f start strict hb fit

end Erdos41.GlobalRank10
#print axioms Erdos41.GlobalRank10.unique
