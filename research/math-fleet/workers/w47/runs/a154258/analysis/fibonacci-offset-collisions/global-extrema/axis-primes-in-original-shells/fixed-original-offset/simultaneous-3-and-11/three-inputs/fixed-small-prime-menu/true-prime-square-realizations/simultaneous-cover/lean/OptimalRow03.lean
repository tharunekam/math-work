import OptimalCoverKernel
import TrueProfileCover03
import OptimalOrder117
import OptimalOrder128
import OptimalOrder139
import OptimalOrder151

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalRow03
open OptimalCover TrueProfileCover03 OptimalPrimeGraph

def entries : List (ℕ × ℕ) := [(3,297),(11,6769),(27,1245)]
theorem root_prime : profile.root.Prime := prime_10030407424921016415583907302552221027073351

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
    change (h,u)∈[(3,297),(11,6769),(27,1245)] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mark
    rcases mark with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨by decide,100609073109910655561845657442670252521609771385174890344470416739759950658108334368907,13,6,prime_100609073109910655561845657442670252521609771385174890344470416739759950658108334368907,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,100609073109910655561845657442670252521609771385174890344470416739759950658108334362443,20,3,prime_100609073109910655561845657442670252521609771385174890344470416739759950658108334362443,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,100609073109910655561845657442670252521609771385174890344470416739759950658108334367983,11,9,prime_100609073109910655561845657442670252521609771385174890344470416739759950658108334367983,by decide +kernel,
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
end A154258.OptimalRow03
