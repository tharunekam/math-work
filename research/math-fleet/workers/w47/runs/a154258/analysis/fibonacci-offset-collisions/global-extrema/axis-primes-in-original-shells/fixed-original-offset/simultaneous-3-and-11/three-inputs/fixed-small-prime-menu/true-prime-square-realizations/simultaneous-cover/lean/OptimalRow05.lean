import OptimalCoverKernel
import TrueProfileCover05
import OptimalOrder211
import OptimalOrder224
import OptimalOrder243
import OptimalOrder250

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalRow05
open OptimalCover TrueProfileCover05 OptimalPrimeGraph

def entries : List (ℕ × ℕ) := [(3,5337),(11,1661),(27,237)]
theorem root_prime : profile.root.Prime := prime_10020686773957207630002506928146215103504551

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
    change (h,u)∈[(3,5337),(11,1661),(27,237)] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mark
    rcases mark with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨by decide,100414163421760909203877844710366294396900604292088168199343635770551502562122077706267,19,9,prime_100414163421760909203877844710366294396900604292088168199343635770551502562122077706267,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,100414163421760909203877844710366294396900604292088168199343635770551502562122077709951,17,6,prime_100414163421760909203877844710366294396900604292088168199343635770551502562122077709951,by decide +kernel,
        by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨by decide,100414163421760909203877844710366294396900604292088168199343635770551502562122077711391,13,3,prime_100414163421760909203877844710366294396900604292088168199343635770551502562122077711391,by decide +kernel,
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
end A154258.OptimalRow05
