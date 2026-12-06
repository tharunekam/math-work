module
prelude
public import AbsoluteB3Obstructions
public import FiveSiteClassification

@[expose] public section
namespace Erdos41.SingletonBatchPatterns
open AbsoluteB3Obstructions

theorem from_3 {P : Nat → Prop} (x1 x2 x3 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3)
    (h12 : x1<x2) (h23 : x2<x3)
    (witness : SevenPairObstructions.Obstruction (fun t => t∈[x1]) x2 x3) : Forbidden P := by
  cases witness with
  | together a b c d ha hb hc hd eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    have eqc : c=x1 := by simpa only [List.mem_singleton] using hc
    subst c
    have eqd : d=x1 := by simpa only [List.mem_singleton] using hd
    subst d
    omega
  | unit a b c d ha hb hc hd eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    have eqc : c=x1 := by simpa only [List.mem_singleton] using hc
    subst c
    have eqd : d=x1 := by simpa only [List.mem_singleton] using hd
    subst d
    omega
  | twoOne a b c ha hb hc eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    have eqc : c=x1 := by simpa only [List.mem_singleton] using hc
    subst c
    exact .plus1_minus2_plus1 x1 x2 x3 px1 px2 px3
      (h12) (h23) (by omega)
  | threeOne a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    exact .plus2_minus3_plus1 x1 x2 x3 px1 px2 px3
      (h12) (h23) (by omega)
  | oneTwo a b c ha hb hc eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    have eqc : c=x1 := by simpa only [List.mem_singleton] using hc
    subst c
    omega
  | twoTwo a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    omega
  | threeTwo a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus3_plus2 x1 x2 x3 px1 px2 px3
      (h12) (h23) (by omega)

theorem from_4 {P : Nat → Prop} (x1 x2 x3 x4 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3) (px4 : P x4)
    (h12 : x1<x2) (h23 : x2<x3) (h34 : x3<x4)
    (witness : ThreeSiteObstructions.Obstruction (fun t => t∈[x1]) x2 x3 x4) : Forbidden P := by
  cases witness with
  | minus3_plus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus3_plus1_plus1 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)
  | minus2_minus1_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    exact .plus2_minus2_minus1_plus1 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)
  | minus2_minus1_plus2 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus2_minus1_plus2 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)
  | minus2_plus1_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    omega
  | minus1_minus2_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    exact .plus2_minus1_minus2_plus1 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)
  | minus1_minus2_plus2 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus1_minus2_plus2 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)
  | minus1_minus1_plus1 a b c ha hb hc eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    have eqc : c=x1 := by simpa only [List.mem_singleton] using hc
    subst c
    exact .plus1_minus1_minus1_plus1 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)
  | minus1_minus1_plus2 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    omega
  | minus1_plus1_plus1 a b c ha hb hc eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    have eqc : c=x1 := by simpa only [List.mem_singleton] using hc
    subst c
    omega
  | plus1_minus3_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_plus1_minus3_plus1 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)
  | plus1_minus3_plus2 eq =>
    exact .plus1_minus3_plus2 x2 x3 x4 px2 px3 px4
      (h23) (h34) (by omega)
  | plus1_minus2_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    exact .plus1_minus2_plus1 x2 x3 x4 px2 px3 px4
      (h23) (h34) (by omega)
  | plus1_minus1_plus1 a b c ha hb hc eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    have eqc : c=x1 := by simpa only [List.mem_singleton] using hc
    subst c
    omega
  | plus2_minus3_plus1 eq =>
    exact .plus2_minus3_plus1 x2 x3 x4 px2 px3 px4
      (h23) (h34) (by omega)
  | plus2_minus2_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .minus1_plus2_minus2_plus1 x1 x2 x3 x4 px1 px2 px3 px4
      (h12) (h23) (h34) (by omega)

theorem from_5 {P : Nat → Prop} (x1 x2 x3 x4 x5 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3) (px4 : P x4) (px5 : P x5)
    (h12 : x1<x2) (h23 : x2<x3) (h34 : x3<x4) (h45 : x4<x5)
    (witness : FourSiteObstructions.Obstruction (fun t => t∈[x1]) x2 x3 x4 x5) : Forbidden P := by
  cases witness with
  | minus2_minus1_plus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus2_minus1_plus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | minus2_plus1_minus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus2_plus1_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | minus1_minus2_plus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus1_minus2_plus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | minus1_minus1_minus1_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    exact .plus2_minus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | minus1_minus1_minus1_plus2 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus1_minus1_minus1_plus2 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | minus1_minus1_plus1_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    omega
  | minus1_plus1_minus2_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus1_plus1_minus2_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | minus1_plus1_minus1_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    omega
  | minus1_plus2_minus2_plus1 eq =>
    exact .minus1_plus2_minus2_plus1 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus1_minus3_plus1_plus1 eq =>
    exact .plus1_minus3_plus1_plus1 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus1_minus2_minus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_plus1_minus2_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | plus1_minus2_minus1_plus2 eq =>
    exact .plus1_minus2_minus1_plus2 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus1_minus1_minus2_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_plus1_minus1_minus2_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | plus1_minus1_minus2_plus2 eq =>
    exact .plus1_minus1_minus2_plus2 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus1_minus1_minus1_plus1 a b ha hb eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    have eqb : b=x1 := by simpa only [List.mem_singleton] using hb
    subst b
    exact .plus1_minus1_minus1_plus1 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus1_plus1_minus3_plus1 eq =>
    exact .plus1_plus1_minus3_plus1 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus1_plus1_minus2_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .minus1_plus1_plus1_minus2_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)
  | plus2_minus2_minus1_plus1 eq =>
    exact .plus2_minus2_minus1_plus1 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus2_minus1_minus2_plus1 eq =>
    exact .plus2_minus1_minus2_plus1 x2 x3 x4 x5 px2 px3 px4 px5
      (h23) (h34) (h45) (by omega)
  | plus2_minus1_minus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .minus1_plus2_minus1_minus1_plus1 x1 x2 x3 x4 x5 px1 px2 px3 px4 px5
      (h12) (h23) (h34) (h45) (by omega)

theorem from_6 {P : Nat → Prop} (x1 x2 x3 x4 x5 x6 : Nat)
    (px1 : P x1) (px2 : P x2) (px3 : P x3) (px4 : P x4) (px5 : P x5) (px6 : P x6)
    (h12 : x1<x2) (h23 : x2<x3) (h34 : x3<x4) (h45 : x4<x5) (h56 : x5<x6)
    (witness : FiveSiteObstructions.Obstruction (fun t => t∈[x1]) x2 x3 x4 x5 x6) : Forbidden P := by
  cases witness with
  | minus1_minus1_minus1_plus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus1_minus1_minus1_plus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6
      (h12) (h23) (h34) (h45) (h56) (by omega)
  | minus1_minus1_plus1_minus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus1_minus1_plus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6
      (h12) (h23) (h34) (h45) (h56) (by omega)
  | minus1_plus1_minus1_minus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_minus1_plus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6
      (h12) (h23) (h34) (h45) (h56) (by omega)
  | minus1_plus1_plus1_minus2_plus1 eq =>
    exact .minus1_plus1_plus1_minus2_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | minus1_plus2_minus1_minus1_plus1 eq =>
    exact .minus1_plus2_minus1_minus1_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_minus2_minus1_plus1_plus1 eq =>
    exact .plus1_minus2_minus1_plus1_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_minus2_plus1_minus1_plus1 eq =>
    exact .plus1_minus2_plus1_minus1_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_minus1_minus2_plus1_plus1 eq =>
    exact .plus1_minus1_minus2_plus1_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_minus1_minus1_minus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .plus1_plus1_minus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6
      (h12) (h23) (h34) (h45) (h56) (by omega)
  | plus1_minus1_minus1_minus1_plus2 eq =>
    exact .plus1_minus1_minus1_minus1_plus2 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_minus1_plus1_minus2_plus1 eq =>
    exact .plus1_minus1_plus1_minus2_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_plus1_minus2_minus1_plus1 eq =>
    exact .plus1_plus1_minus2_minus1_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_plus1_minus1_minus2_plus1 eq =>
    exact .plus1_plus1_minus1_minus2_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)
  | plus1_plus1_minus1_minus1_plus1 a ha eq =>
    have eqa : a=x1 := by simpa only [List.mem_singleton] using ha
    subst a
    exact .minus1_plus1_plus1_minus1_minus1_plus1 x1 x2 x3 x4 x5 x6 px1 px2 px3 px4 px5 px6
      (h12) (h23) (h34) (h45) (h56) (by omega)
  | plus2_minus1_minus1_minus1_plus1 eq =>
    exact .plus2_minus1_minus1_minus1_plus1 x2 x3 x4 x5 x6 px2 px3 px4 px5 px6
      (h23) (h34) (h45) (h56) (by omega)

end Erdos41.SingletonBatchPatterns
#print axioms Erdos41.SingletonBatchPatterns.from_6
