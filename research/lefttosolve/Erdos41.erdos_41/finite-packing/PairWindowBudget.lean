module
prelude
public import CubicWindowPacking

@[expose] public section
namespace Erdos41.PairWindowBudget
open CubicWindowPacking

def Valid (P : Nat → Prop) (r : Row) : Prop :=
  P r.x ∧ P r.y ∧ P r.z ∧ r.x≤r.y ∧ r.z≠r.x ∧ r.z≠r.y

private theorem supported {P : Nat → Prop} {a b c : Nat} (ha : P a) (hb : P b) (hc : P c) :
    ∀ t∈[a,b,c],P t := by
  intro t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> assumption

theorem injective (P : Nat → Prop) (unique : ListTripleBridge.Unique P) (r s : Row)
    (hr : Valid P r) (hs : Valid P s) (same : r.signedValue=s.signedValue) : r=s := by
  obtain ⟨x,y,z⟩:=r
  obtain ⟨u,v,w⟩:=s
  rcases hr with ⟨hx,hy,hz,hxy,zx,zy⟩
  rcases hs with ⟨hu,hv,hw,huv,_,_⟩
  change x≤y at hxy
  change u≤v at huv
  change z≠x at zx
  change z≠y at zy
  change (x:Int)+y-z=(u:Int)+v-w at same
  have perm : [w,x,y].Perm [z,u,v] :=
    unique _ _ (supported hw hx hy) (supported hz hu hv) rfl rfl
      (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have hz' := perm.mem_iff.mpr (show z∈[z,u,v] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz'
  have eqz : w=z := by omega
  subst w
  have both:=perm.cons_inv
  have hxu:=both.mem_iff.mp (show x∈[x,y] by simp)
  have hux:=both.mem_iff.mpr (show u∈[u,v] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hxu hux
  have equ : x=u := by omega
  have eqv : y=v := by omega
  cases equ
  cases eqv
  rfl

/-- A common signed budget across all centers, allowing repeated positive
summands and every relative order of the center and summands. -/
theorem shared_capacity (P : Nat → Prop) (uniq : ListTripleBridge.Unique P)
    (rows : List Row) (H : Nat) (distinct : rows.Nodup)
    (valid : ∀ r ∈ rows, Valid P r)
    (bound : ∀ r ∈ rows, -(H : Int) ≤ r.signedValue ∧ r.signedValue ≤ (H : Int)) :
    rows.length ≤ 2*H+1 := by
  let code (r : Row) := (r.signedValue+(H : Int)).toNat
  have codes : (rows.map code).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ distinct
    intro r s hr hs hne he
    have br := bound r hr
    have bs := bound s hs
    apply hne
    apply injective P uniq r s (valid r hr) (valid s hs)
    change (r.signedValue+(H : Int)).toNat = (s.signedValue+(H : Int)).toNat at he
    omega
  have covered : (rows.map code) ⊆ List.range (2*H+1) := by
    intro n hn
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hn
    have br := bound r hr
    apply List.mem_range.mpr
    dsimp only [code]
    omega
  simpa only [List.length_map, List.length_range] using codes.length_le_of_subset covered

end Erdos41.PairWindowBudget
#print axioms Erdos41.PairWindowBudget.shared_capacity
