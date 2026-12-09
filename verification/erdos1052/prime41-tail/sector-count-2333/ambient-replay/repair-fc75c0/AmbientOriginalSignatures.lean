module
prelude
import Repeated41SectorAmbient
open Repeated41ForestSplit Repeated41SectorCount Repeated41SectorAmbient

example {q i : Nat} {P : List Nat} {tag : Nat → Option Nat} :
    q ∈ support P tag i ↔ q ∈ P ∧ tag q = some i := @Repeated41SectorAmbient.mem_support q i P tag

example {P ids : List Nat} {tag : Nat → Option Nat} {a e : Nat}
    (vertices : P.Nodup) (positive : ∀ p ∈ P, 0<p) (indices : ids.Nodup)
    (known : core10 ⊆ P) (clear : ∀ i ∈ ids, touches tag i = false)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    num core10 * (ids.map (fun i => num (support P tag i))).prod <
      2*core10.prod * (ids.map (fun i => (support P tag i).prod)).prod := @Repeated41SectorAmbient.joint_euler P ids tag a e vertices positive indices known clear balance

example {P ids : List Nat} {tag : Nat → Option Nat} {a e : Nat}
    (vertices : P.Nodup) (positive : ∀ p ∈ P, 0<p) (indices : ids.Nodup)
    (known : core10 ⊆ P) (clear : ∀ i ∈ ids, touches tag i = false)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    18128 * (ids.map (fun i => num (support P tag i))).prod <
      18129 * (ids.map (fun i => (support P tag i).prod)).prod := @Repeated41SectorAmbient.joint_rational_cap P ids tag a e vertices positive indices known clear balance

example {P rs : List Nat} {tag : Nat → Option Nat} {a e : Nat}
    (vertices : P.Nodup) (positive : ∀ p ∈ P, 0<p) (indices : rs.Nodup)
    (known : core10 ⊆ P)
    (balance : (2^a+1)*(41^e+1)*num P=2^(a+1)*41^e*P.prod) :
    let ids := (allIds rs).filter (fun i => !(touches tag i))
    18128 * (ids.map (fun i => num (support P tag i))).prod <
      18129 * (ids.map (fun i => (support P tag i).prod)).prod := @Repeated41SectorAmbient.unanchored_rational_cap P rs tag a e vertices positive indices known balance
