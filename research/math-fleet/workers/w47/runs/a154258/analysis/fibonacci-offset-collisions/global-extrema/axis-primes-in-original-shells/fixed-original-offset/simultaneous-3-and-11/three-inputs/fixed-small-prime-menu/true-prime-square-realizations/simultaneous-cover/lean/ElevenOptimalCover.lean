import OptimalRow01
import OptimalRow02
import OptimalRow03
import OptimalRow04
import OptimalRow05
import OptimalRow06
import OptimalRow07
import OptimalRow08
import OptimalRow09
import OptimalRow10
import OptimalRow11

set_option maxHeartbeats 0
set_option maxRecDepth 200000
namespace A154258.OptimalCover

def actualRoots : Finset ℕ := ([10019524881191164152358419821041226101182151,10036822178412454084528488062372327851064551,10030407424921016415583907302552221027073351,10027583531903502863433927257108011444887751,10020686773957207630002506928146215103504551,10000509425715642114487369576627387694132551,100420370525860449211075367925930255751,10032168761545971680189841740234486959470151,100008710038886777462284280726600816551,10025304874420167247382880335368957208910151,10002332831581322975094860880373475907044551] : List ℕ).toFinset

theorem actual_size : actualRoots.card=11 := by decide +kernel
theorem actual_primes {m : ℕ} (mem : m∈actualRoots) : m.Prime := by
  have listed : m∈[10019524881191164152358419821041226101182151,10036822178412454084528488062372327851064551,10030407424921016415583907302552221027073351,10027583531903502863433927257108011444887751,10020686773957207630002506928146215103504551,10000509425715642114487369576627387694132551,100420370525860449211075367925930255751,10032168761545971680189841740234486959470151,100008710038886777462284280726600816551,10025304874420167247382880335368957208910151,10002332831581322975094860880373475907044551] := List.mem_toFinset.mp mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact OptimalRow01.root_prime
  · exact OptimalRow02.root_prime
  · exact OptimalRow03.root_prime
  · exact OptimalRow04.root_prime
  · exact OptimalRow05.root_prime
  · exact OptimalRow06.root_prime
  · exact OptimalRow07.root_prime
  · exact OptimalRow08.root_prime
  · exact OptimalRow09.root_prime
  · exact OptimalRow10.root_prime
  · exact OptimalRow11.root_prime

theorem single_eleven {m : ℕ} (mem : m∈actualRoots) : AtMostOne m 11 := by
  have listed : m∈[10019524881191164152358419821041226101182151,10036822178412454084528488062372327851064551,10030407424921016415583907302552221027073351,10027583531903502863433927257108011444887751,10020686773957207630002506928146215103504551,10000509425715642114487369576627387694132551,100420370525860449211075367925930255751,10032168761545971680189841740234486959470151,100008710038886777462284280726600816551,10025304874420167247382880335368957208910151,10002332831581322975094860880373475907044551] := List.mem_toFinset.mp mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact OptimalRow01.unique_eleven
  · exact OptimalRow02.unique_eleven
  · exact OptimalRow03.unique_eleven
  · exact OptimalRow04.unique_eleven
  · exact OptimalRow05.unique_eleven
  · exact OptimalRow06.unique_eleven
  · exact OptimalRow07.unique_eleven
  · exact OptimalRow08.unique_eleven
  · exact OptimalRow09.unique_eleven
  · exact OptimalRow10.unique_eleven
  · exact OptimalRow11.unique_eleven

theorem optimal_cover : Covers actualRoots := by
  intro h u member
  have listed : (h,u)∈[(3,93),(3,381),(3,297),(3,585),(3,5337),(3,3635),(11,59),(11,991),(11,6769),(11,635),(11,1661),(11,779),(11,1211),(11,7921),(11,3635),(11,7955),(11,8531),(27,5),(27,237),(27,1601),(27,4185),(27,65),(27,779),(27,1245),(27,3635),(27,5609),(27,7929),(27,8531)] := List.mem_toFinset.mp member
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at listed
  rcases listed with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨10019524881191164152358419821041226101182151,by decide +kernel,(OptimalRow01.exact_outcome 3 93 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10036822178412454084528488062372327851064551,by decide +kernel,(OptimalRow02.exact_outcome 3 381 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10030407424921016415583907302552221027073351,by decide +kernel,(OptimalRow03.exact_outcome 3 297 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10027583531903502863433927257108011444887751,by decide +kernel,(OptimalRow04.exact_outcome 3 585 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10020686773957207630002506928146215103504551,by decide +kernel,(OptimalRow05.exact_outcome 3 5337 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10000509425715642114487369576627387694132551,by decide +kernel,(OptimalRow06.exact_outcome 3 3635 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10019524881191164152358419821041226101182151,by decide +kernel,(OptimalRow01.exact_outcome 11 59 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10036822178412454084528488062372327851064551,by decide +kernel,(OptimalRow02.exact_outcome 11 991 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10030407424921016415583907302552221027073351,by decide +kernel,(OptimalRow03.exact_outcome 11 6769 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10027583531903502863433927257108011444887751,by decide +kernel,(OptimalRow04.exact_outcome 11 635 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10020686773957207630002506928146215103504551,by decide +kernel,(OptimalRow05.exact_outcome 11 1661 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10000509425715642114487369576627387694132551,by decide +kernel,(OptimalRow06.exact_outcome 11 779 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨100420370525860449211075367925930255751,by decide +kernel,(OptimalRow07.exact_outcome 11 1211 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10032168761545971680189841740234486959470151,by decide +kernel,(OptimalRow08.exact_outcome 11 7921 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨100008710038886777462284280726600816551,by decide +kernel,(OptimalRow09.exact_outcome 11 3635 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10025304874420167247382880335368957208910151,by decide +kernel,(OptimalRow10.exact_outcome 11 7955 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10002332831581322975094860880373475907044551,by decide +kernel,(OptimalRow11.exact_outcome 11 8531 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10019524881191164152358419821041226101182151,by decide +kernel,(OptimalRow01.exact_outcome 27 5 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10020686773957207630002506928146215103504551,by decide +kernel,(OptimalRow05.exact_outcome 27 237 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨100008710038886777462284280726600816551,by decide +kernel,(OptimalRow09.exact_outcome 27 1601 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10036822178412454084528488062372327851064551,by decide +kernel,(OptimalRow02.exact_outcome 27 4185 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10000509425715642114487369576627387694132551,by decide +kernel,(OptimalRow06.exact_outcome 27 65 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10025304874420167247382880335368957208910151,by decide +kernel,(OptimalRow10.exact_outcome 27 779 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10030407424921016415583907302552221027073351,by decide +kernel,(OptimalRow03.exact_outcome 27 1245 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨100420370525860449211075367925930255751,by decide +kernel,(OptimalRow07.exact_outcome 27 3635 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10002332831581322975094860880373475907044551,by decide +kernel,(OptimalRow11.exact_outcome 27 5609 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10027583531903502863433927257108011444887751,by decide +kernel,(OptimalRow04.exact_outcome 27 7929 (by decide)).mpr (by decide +kernel)⟩
  · exact ⟨10032168761545971680189841740234486959470151,by decide +kernel,(OptimalRow08.exact_outcome 27 8531 (by decide)).mpr (by decide +kernel)⟩

theorem optimal_size (roots : Finset ℕ) (covers : Covers roots)
    (unique : ∀ m ∈ roots, AtMostOne m 11) : actualRoots.card ≤ roots.card := by
  rw [actual_size]
  exact necessary roots covers unique

#print axioms actual_size
#print axioms actual_primes
#print axioms single_eleven
#print axioms optimal_cover
#print axioms optimal_size
end A154258.OptimalCover
