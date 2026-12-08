import SixPrimeProfile
import SixOrder013
import SixOrder026
import SixOrder043
import SixOrder056
import SixOrder068
import SixOrder079
import SixOrder093

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.SixSquare
open SixPrimeProfile SixPrimeGraph

def pairs : List (ℕ × ℕ) := [(3,10191072590114373661078987728327337448840344507879098082165100490534353876107),(3,10191072590114373661078987728327337448840344507879098082165100490534353871067),(11,10191072590114373661078987728327337448840344507879098082165100490534353875201),(11,10191072590114373661078987728327337448840344507879098082165100490534353875633),(27,10191072590114373661078987728327337448840344507879098082165100490534353872793),(27,10191072590114373661078987728327337448840344507879098082165100490534353867897)]

def ShortRepresentation (h p : ℕ) : Prop := p.Prime ∧ Odd p ∧ ∃ i j : ℕ,
  1 < i ∧ 1 < j ∧ (Odd (Nat.fib i) ∨ Odd (Nat.fib j)) ∧ Nat.fib i+(Nat.fib j)^2 < 9000 ∧
  p+Nat.fib i+(Nat.fib j)^2=profile.root^2+h

theorem root_prime : profile.root.Prime := prime_100950842443807142609638698689581786951

theorem exact_six (h p : ℕ) (small_input : h=3 ∨ h=11 ∨ h=27) :
    ShortRepresentation h p ↔ (h,p)∈pairs := by
  constructor
  · rintro ⟨hp,odd,i,j,hi,hj,_,small,rep⟩
    have row := complete small_input hi hj hp odd rep small
    have allpairs : profile.labels.all (fun q => decide ((q.2.1,q.1)∈pairs)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp allpairs (p,h,i,j) row)
  · intro mark
    change (h,p)∈[(3,10191072590114373661078987728327337448840344507879098082165100490534353876107),(3,10191072590114373661078987728327337448840344507879098082165100490534353871067),(11,10191072590114373661078987728327337448840344507879098082165100490534353875201),(11,10191072590114373661078987728327337448840344507879098082165100490534353875633),(27,10191072590114373661078987728327337448840344507879098082165100490534353872793),(27,10191072590114373661078987728327337448840344507879098082165100490534353867897)] at mark
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mark
    rcases mark with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨prime_10191072590114373661078987728327337448840344507879098082165100490534353876107,by decide +kernel,13,6,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨prime_10191072590114373661078987728327337448840344507879098082165100490534353871067,by decide +kernel,19,9,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨prime_10191072590114373661078987728327337448840344507879098082165100490534353875201,by decide +kernel,10,9,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨prime_10191072590114373661078987728327337448840344507879098082165100490534353875633,by decide +kernel,15,7,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨prime_10191072590114373661078987728327337448840344507879098082165100490534353872793,by decide +kernel,15,10,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩
    · exact ⟨prime_10191072590114373661078987728327337448840344507879098082165100490534353867897,by decide +kernel,15,11,by decide,by decide,by decide +kernel,by decide +kernel,by decide +kernel⟩

#print axioms root_prime
#print axioms exact_six
end A154258.SixSquare
