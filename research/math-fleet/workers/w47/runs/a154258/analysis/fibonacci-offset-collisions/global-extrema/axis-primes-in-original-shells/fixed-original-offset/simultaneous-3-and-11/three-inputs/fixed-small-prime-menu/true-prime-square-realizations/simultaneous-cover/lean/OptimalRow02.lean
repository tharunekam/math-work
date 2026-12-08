import OptimalCoverKernel
import TrueProfileCover02
import OptimalOrder070
import OptimalOrder082
import OptimalOrder095
import OptimalOrder109

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalRow02
open OptimalCover TrueProfileCover02 OptimalPrimeGraph

def entries : List (ℕ × ℕ) := [(3,381),(11,991),(27,4185)]
theorem root_prime : profile.root.Prime := prime_10036822178412454084528488062372327851064551

theorem exact_outcome (h u : ℕ) (offset : h=3 ∨ h=11 ∨ h=27) :
    Outcome profile.root h u ↔ (h,u)∈entries := by
  constructor
  · rintro ⟨small,p,i,j,hp,odd,hi,hj,_,val,eq⟩
    have hit := complete offset hi hj hp odd
      (show p+Nat.fib i+(Nat.fib j)^2=profile.root^2+h by omega) (by omega)
    have allrows : profile.labels.all (fun q => decide
      ((q.2.1,Nat.fib q.2.2.1+(Nat.fib q.2.2.2)^2)∈entries)) = true := by decide +kernel
    have found : (h,Nat.fib i+(Nat.fib j)^2)∈entries :=
      of_decide_eq_true (List.all_eq_true.mp allrows (p,h,i,j) hit)
    simpa only [val] using found
  · intro mark
    change (h,u)∈[(3,381),(11,991),(27,4185)] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mark
    rcases mark with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨by decide,100737799441072120290174549686297888113724259106411249108166654418458670471223968831223,14,3,prime_100737799441072120290174549686297888113724259106411249108166654418458670471223968831223,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,100737799441072120290174549686297888113724259106411249108166654418458670471223968830621,16,3,prime_100737799441072120290174549686297888113724259106411249108166654418458670471223968830621,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,100737799441072120290174549686297888113724259106411249108166654418458670471223968827443,19,3,prime_100737799441072120290174549686297888113724259106411249108166654418458670471223968827443,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem unique_eleven : AtMostOne profile.root 11 := by
  intro u v first second
  have x := (exact_outcome 11 u (by decide)).mp first
  have y := (exact_outcome 11 v (by decide)).mp second
  simp [entries] at x y
  omega

#print axioms root_prime
#print axioms exact_outcome
#print axioms unique_eleven
end A154258.OptimalRow02
