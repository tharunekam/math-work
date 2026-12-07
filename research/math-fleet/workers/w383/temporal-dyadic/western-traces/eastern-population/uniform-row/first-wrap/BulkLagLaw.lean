prelude
import BulkTruthTable

namespace Rule30BulkLagLaw
open Rule30BulkTruthTable (blank localWeight black bulk)
open Rule30SectionUniform (cubeSum)
open Rule30SectionLagComparison (patch cube_add)
open Rule30BooleanCube (Bits)

private theorem zero_cube (w : Nat) (v:Bits) : cubeSum w (fun _=>0) v=0:=by
  induction w with
  | zero=>rfl
  | succ w ih=>exact ih

private theorem patch_cube (w k l : Nat) (f : Nat→Bits→Nat) (v:Bits) :
    cubeSum w (fun z=>patch (fun i=>f i z) l k) v=patch (fun i=>cubeSum w (f i) v) l k := by
  induction k with
  | zero=>exact zero_cube w v
  | succ k ih=>
    change cubeSum w (fun z=>patch (fun i=>f i z) l k+f (l+k) z) v=patch _ l k+cubeSum w (f (l+k)) v
    rw [cube_add,ih]

private theorem constant_patch (f : Nat→Nat) (l k c : Nat) (equal:∀j,j<k→f (l+j)=c) :
    patch f l k=k*c := by
  induction k with
  | zero=>simp [patch]
  | succ k ih=>
    rw [patch,ih (fun j h=>equal _ (by omega)),equal k (by omega),Nat.succ_mul]

/-- Integer form of ρ_k ≤ (k+1)ρ_t + ρ_(t+k), where ρ_d is the
normalized bulk black population on the unrestricted first-track return section. -/
theorem comparison (t k : Nat) : 2^t*black k≤black (t+k)+(k+1)*(2^k*black t) := by
  let w:=t+k+1
  have raw:=Rule30SectionLagComparison.average t k t w (by dsimp only [w];omega) blank
  change cubeSum w (localWeight k (t+k)) blank≤cubeSum w (localWeight (t+k) (t+k)) blank+
    cubeSum w (fun z=>patch (fun i=>localWeight t i z) t (k+1)) blank at raw
  rw [patch_cube] at raw
  have left:cubeSum w (localWeight k (t+k)) blank=2^t*black k := by
    exact bulk k t 0
  have patch_eq:patch (fun i=>cubeSum w (localWeight t i) blank) t (k+1)=(k+1)*(2^k*black t):=by
    apply constant_patch
    intro j h
    have b:=bulk t j (k-j)
    rw [show j+t=t+j by omega,show t+j+1+(k-j)=w by dsimp only [w];omega,
        show j+(k-j)=k by omega] at b
    exact b
  rw [patch_eq,left] at raw
  exact raw

end Rule30BulkLagLaw
#print axioms Rule30BulkLagLaw.comparison
