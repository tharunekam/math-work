import ExactInternalIntegration
import CircleSpokeOrders
import SharpInternalRow7
import SharpInternalRow8
import SharpInternalRow9
import SharpInternalRow10
import SharpInternalRow12
import SharpInternalRow13
import SharpInternalRow14
import SharpInternalRow15
import SharpInternalRow16
import SharpInternalRow18
import SharpInternalRow20
import SharpInternalRow22
import SharpInternalRow24
import SharpInternalRow30
import Extremizer7
import Extremizer8
import Extremizer9
import Extremizer10
import Extremizer12
import Extremizer13
import Extremizer14
import Extremizer15
import Extremizer16
import Extremizer18
import Extremizer20
import Extremizer22
import Extremizer24
import Extremizer30

namespace Erdos132.ExactInternalIntegration
open Erdos132.ExactInternalRows Erdos132.ExplicitOldSpoke
set_option maxHeartbeats 0

theorem exact7 {z : ℂ} (prim : IsPrimitiveRoot z 7) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 7 z p).card=2 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 7 z q).card≤2 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 7 z p).card=2 ∧ _
  have parameters:=CircleSpokeOrders.reflects row7 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row7.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 7 z q).card≤2 :=
    nat_cap row7 checked7 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order7.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact8 {z : ℂ} (prim : IsPrimitiveRoot z 8) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 8 z p).card=3 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 8 z q).card≤3 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 8 z p).card=3 ∧ _
  have parameters:=CircleSpokeOrders.reflects row8 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row8.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 8 z q).card≤3 :=
    nat_cap row8 checked8 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order8.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact9 {z : ℂ} (prim : IsPrimitiveRoot z 9) :
    let p:=1+z^3-z^1
    p≠0 ∧ ‖p‖≠1 ∧ (hits 9 z p).card=4 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 9 z q).card≤4 := by
  let p:=1+z^3-z^1
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 9 z p).card=4 ∧ _
  have parameters:=CircleSpokeOrders.reflects row9 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row9.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 9 z q).card≤4 :=
    nat_cap row9 checked9 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order9.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact10 {z : ℂ} (prim : IsPrimitiveRoot z 10) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 10 z p).card=3 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 10 z q).card≤3 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 10 z p).card=3 ∧ _
  have parameters:=CircleSpokeOrders.reflects row10 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row10.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 10 z q).card≤3 :=
    nat_cap row10 checked10 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order10.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact12 {z : ℂ} (prim : IsPrimitiveRoot z 12) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 12 z p).card=6 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 12 z q).card≤6 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 12 z p).card=6 ∧ _
  have parameters:=CircleSpokeOrders.reflects row12 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row12.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 12 z q).card≤6 :=
    nat_cap row12 checked12 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order12.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact13 {z : ℂ} (prim : IsPrimitiveRoot z 13) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 13 z p).card=2 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 13 z q).card≤2 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 13 z p).card=2 ∧ _
  have parameters:=CircleSpokeOrders.reflects row13 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row13.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 13 z q).card≤2 :=
    nat_cap row13 checked13 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order13.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact14 {z : ℂ} (prim : IsPrimitiveRoot z 14) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 14 z p).card=4 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 14 z q).card≤4 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 14 z p).card=4 ∧ _
  have parameters:=CircleSpokeOrders.reflects row14 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row14.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 14 z q).card≤4 :=
    nat_cap row14 checked14 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order14.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact15 {z : ℂ} (prim : IsPrimitiveRoot z 15) :
    let p:=1+z^5-z^1
    p≠0 ∧ ‖p‖≠1 ∧ (hits 15 z p).card=4 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 15 z q).card≤4 := by
  let p:=1+z^5-z^1
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 15 z p).card=4 ∧ _
  have parameters:=CircleSpokeOrders.reflects row15 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row15.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 15 z q).card≤4 :=
    nat_cap row15 checked15 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order15.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact16 {z : ℂ} (prim : IsPrimitiveRoot z 16) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 16 z p).card=3 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 16 z q).card≤3 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 16 z p).card=3 ∧ _
  have parameters:=CircleSpokeOrders.reflects row16 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row16.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 16 z q).card≤3 :=
    nat_cap row16 checked16 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order16.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact18 {z : ℂ} (prim : IsPrimitiveRoot z 18) :
    let p:=1+z^1-z^3
    p≠0 ∧ ‖p‖≠1 ∧ (hits 18 z p).card=6 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 18 z q).card≤6 := by
  let p:=1+z^1-z^3
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 18 z p).card=6 ∧ _
  have parameters:=CircleSpokeOrders.reflects row18 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row18.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 18 z q).card≤6 :=
    nat_cap row18 checked18 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order18.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact20 {z : ℂ} (prim : IsPrimitiveRoot z 20) :
    let p:=1+z^4-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 20 z p).card=5 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 20 z q).card≤5 := by
  let p:=1+z^4-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 20 z p).card=5 ∧ _
  have parameters:=CircleSpokeOrders.reflects row20 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row20.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 20 z q).card≤5 :=
    nat_cap row20 checked20 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order20.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact22 {z : ℂ} (prim : IsPrimitiveRoot z 22) :
    let p:=1+z^1-z^2
    p≠0 ∧ ‖p‖≠1 ∧ (hits 22 z p).card=3 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 22 z q).card≤3 := by
  let p:=1+z^1-z^2
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 22 z p).card=3 ∧ _
  have parameters:=CircleSpokeOrders.reflects row22 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row22.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 22 z q).card≤3 :=
    nat_cap row22 checked22 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order22.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact24 {z : ℂ} (prim : IsPrimitiveRoot z 24) :
    let p:=1+z^1-z^5
    p≠0 ∧ ‖p‖≠1 ∧ (hits 24 z p).card=8 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 24 z q).card≤8 := by
  let p:=1+z^1-z^5
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 24 z p).card=8 ∧ _
  have parameters:=CircleSpokeOrders.reflects row24 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row24.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 24 z q).card≤8 :=
    nat_cap row24 checked24 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order24.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

theorem exact30 {z : ℂ} (prim : IsPrimitiveRoot z 30) :
    let p:=1+z^1-z^5
    p≠0 ∧ ‖p‖≠1 ∧ (hits 30 z p).card=9 ∧
      ∀q : ℂ,q≠0→‖q‖≠1→(hits 30 z q).card≤9 := by
  let p:=1+z^1-z^5
  change p≠0 ∧ ‖p‖≠1 ∧ (hits 30 z p).card=9 ∧ _
  have parameters:=CircleSpokeOrders.reflects row30 (by decide +kernel)
  obtain ⟨prime,large,pos,hg⟩:=parameters
  letI : Fact row30.prime.Prime:=⟨prime⟩
  have upper (q : ℂ) (nc:q≠0) (oc:‖q‖≠1) : (hits 30 z q).card≤9 :=
    nat_cap row30 checked30 large pos (by decide) prim hg q nc oc
  obtain ⟨nc,oc,lower⟩:=Order30.witness prim
  exact ⟨nc,oc,Nat.le_antisymm (upper p nc oc) lower,upper⟩

end Erdos132.ExactInternalIntegration
#print axioms Erdos132.ExactInternalIntegration.exact7
#print axioms Erdos132.ExactInternalIntegration.exact8
#print axioms Erdos132.ExactInternalIntegration.exact9
#print axioms Erdos132.ExactInternalIntegration.exact10
#print axioms Erdos132.ExactInternalIntegration.exact12
#print axioms Erdos132.ExactInternalIntegration.exact13
#print axioms Erdos132.ExactInternalIntegration.exact14
#print axioms Erdos132.ExactInternalIntegration.exact15
#print axioms Erdos132.ExactInternalIntegration.exact16
#print axioms Erdos132.ExactInternalIntegration.exact18
#print axioms Erdos132.ExactInternalIntegration.exact20
#print axioms Erdos132.ExactInternalIntegration.exact22
#print axioms Erdos132.ExactInternalIntegration.exact24
#print axioms Erdos132.ExactInternalIntegration.exact30
