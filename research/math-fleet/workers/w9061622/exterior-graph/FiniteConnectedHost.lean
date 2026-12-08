module
public import FinitePairFirst
public import FinitePairSound
public import EquitableExteriorWeights
public import LargeHostPrincipalGap
@[expose] public section
namespace Erdos552.ExteriorGraph
open Erdos552.FinitePairScan
set_option maxRecDepth 60000
set_option maxHeartbeats 0

private theorem second_127 : rejectBlock 65 63 = true := by decide +kernel

private theorem block_member {q i start len : Nat} (h : rejectBlock start len=true)
    (lo : start≤i) (hi : i<start+len) (eq : q=2*i) : rejectDegree q=true := by
  have mem : i ∈ List.range' start len := List.mem_range'.mpr ⟨i-start,by omega,by omega⟩
  simpa only [eq] using List.all_eq_true.mp h i mem

/-- Finite connected range, without any real-rank hypotheses. -/
theorem finite_connected_host_excluded {p s q : Nat} (F : Family p s q) (even : q%2=0)
    (lo : 6≤q) (hi : q≤254) (gap : q+4<4*p-(q*q+q+1)) : False := by
  have check : rejectDegree q=true := by
    by_cases half : q/2≤64
    · exact block_member (i:=q/2) first_64 (by omega) (by omega) (by omega)
    · exact block_member (i:=q/2) second_127 (by omega) (by omega) (by omega)
  obtain ⟨a,b,alpha,beta,gamma,delta,pos,ab,lam,ca,cb,bal,A,B,wedge,_⟩ :=
    equitable_exterior_counts F even gap
  exact incompatible check lo pos ab (by omega) (by omega) ca cb bal A B wedge

theorem finite_host_excluded {p s q : Nat} (F : Family p s q) (hp : 0<p) (even : q%2=0)
    (lo : 18≤q) (hi : q≤254) : False :=
  finite_connected_host_excluded F even (by omega) hi (large_host_principal_gap F hp even lo)

#print axioms finite_connected_host_excluded
#print axioms finite_host_excluded
end Erdos552.ExteriorGraph
