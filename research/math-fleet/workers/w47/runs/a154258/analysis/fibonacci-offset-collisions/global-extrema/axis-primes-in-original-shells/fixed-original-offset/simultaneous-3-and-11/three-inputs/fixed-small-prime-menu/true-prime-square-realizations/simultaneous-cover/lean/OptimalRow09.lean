import OptimalCoverKernel
import TrueProfileCover09
import OptimalOrder395
import OptimalOrder406
import OptimalOrder419
import OptimalOrder436

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalRow09
open OptimalCover TrueProfileCover09 OptimalPrimeGraph

def entries : List (ℕ × ℕ) := [(3,297),(11,3635),(27,1601)]
theorem root_prime : profile.root.Prime := prime_100008710038886777462284280726600816551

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
    change (h,u)∈[(3,297),(11,3635),(27,1601)] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mark
    rcases mark with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨by decide,10001742083642132901632430598891641380572522469383963435330983172579955535307,13,6,prime_10001742083642132901632430598891641380572522469383963435330983172579955535307,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,10001742083642132901632430598891641380572522469383963435330983172579955531977,15,10,prime_10001742083642132901632430598891641380572522469383963435330983172579955531977,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,10001742083642132901632430598891641380572522469383963435330983172579955534027,17,3,prime_10001742083642132901632430598891641380572522469383963435330983172579955534027,by decide +kernel,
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
end A154258.OptimalRow09
