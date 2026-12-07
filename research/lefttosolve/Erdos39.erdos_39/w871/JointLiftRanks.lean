prelude
import InitialLiftInventory
import LiftedPrime

namespace Erdos39.JointLiftRanks
open Arc123Arithmetic TerminalChain TwoLiftGap

/-- Initial rows use their true scale offset; terminal rows carry the actual
block selected in the continuation from the jointly unused classes. -/
abbrev Key (bs : List Block) := Sum (Fin 27) {b : Block // b∈bs}

def ranks {bs : List Block} : Key bs → List Nat
  | .inl i => InitialLiftInventory.ranks i.val
  | .inr b => b.val.ranks

def origin {bs : List Block} : Key bs → Nat
  | .inl i => InitialLiftInventory.origin i.val
  | .inr b => b.val.origin

theorem rank_data {bs last} (walk : Chain 0 InitialLiftInventory.pool bs last)
    (b : Key bs) {r : Nat} (hr : r∈ranks b) :
    r<2*p ∧ low p (origin b) r < (c:Int) := by
  cases b with
  | inl i => exact InitialLiftInventory.member i.val i.isLt r hr
  | inr b =>
    have h := TerminalFamily.rank_data walk b.val b.property r hr
    exact ⟨h.1,h.2.1⟩

private theorem cross {bs last} (walk : Chain 0 InitialLiftInventory.pool bs last)
    {k : Fin 27} {b : Block} (hb : b∈bs) {r s : Nat}
    (hr : r∈InitialLiftInventory.ranks k.val) (hs : s∈b.ranks) : r%p ≠ s%p := by
  have h := (TerminalFamily.rank_data walk b hb s hs).2.2
  exact ((InitialLiftInventory.pool_spec.2.2 _).mp h).2 k.val k.isLt r hr

theorem class_exclusive {bs last} (walk : Chain 0 InitialLiftInventory.pool bs last)
    {b d : Key bs} {r s : Nat} (hr : r∈ranks b) (hs : s∈ranks d) (he : r%p=s%p) :
    b=d := by
  cases b with
  | inl i =>
    cases d with
    | inl j =>
      exact congrArg Sum.inl (Fin.ext (InitialLiftInventory.class_exclusive i.isLt j.isLt hr hs he).1)
    | inr d => exact False.elim (cross walk (k:=i) d.property hr hs he)
  | inr b =>
    cases d with
    | inl j => exact False.elim (cross walk (k:=j) b.property hs hr he.symm)
    | inr d =>
      exact congrArg Sum.inr (Subtype.ext (TerminalFamily.class_exclusive walk b.val b.property d.val
        d.property r hr s hs he))

/-- Equal positive mark differences recover both endpoints and the block
throughout the single 52-block lifted prefix. -/
theorem pair_unique {bs last} (walk : Chain 0 InitialLiftInventory.pool bs last)
    {k l : Key bs} {a b x y : Nat} (ha : a∈ranks k) (hb : b∈ranks k)
    (hx : x∈ranks l) (hy : y∈ranks l) (hab : a<b)
    (he : mark c p (origin k) b-mark c p (origin k) a =
      mark c p (origin l) y-mark c p (origin l) x) :
    k=l ∧ a=x ∧ b=y := by
  let orig : Key bs → Int := fun k => (origin k:Int)
  let chosen : Key bs → Int → Prop := fun k z => ∃ r∈ranks k, z=(r:Int)
  have bounds {v : Key bs} {z : Int} : chosen v z → 0≤z ∧ z<2*(775000000000019:Int) := by
    rintro ⟨r,hr,rfl⟩
    have h : r<1550000000000038 := (rank_data walk v hr).1
    omega
  have digits {v : Key bs} {z : Int} :
      chosen v z → low 775000000000019 (orig v) z<376000000000000 := by
    rintro ⟨r,hr,rfl⟩
    exact (rank_data walk v hr).2
  have disjoint {v w : Key bs} {z t : Int} : chosen v z → chosen w t →
      z%(775000000000019:Int)=t%(775000000000019:Int) → v=w := by
    rintro ⟨r,hr,rfl⟩ ⟨s,hs,rfl⟩ hh
    change (r:Int)%(p:Int)=(s:Int)%(p:Int) at hh
    rw [Int.ofNat_mod_ofNat,Int.ofNat_mod_ofNat] at hh
    exact class_exclusive walk hr hs (Int.ofNat_inj.mp hh)
  obtain ⟨hk,hb',ha'⟩ := LiftedPrime.actual_pair_unique orig chosen bounds digits disjoint
    (k:=k) (l:=l) (i:=(b:Int)) (j:=(a:Int)) (a:=(y:Int)) (b:=(x:Int))
    ⟨b,hb,rfl⟩ ⟨a,ha,rfl⟩ ⟨y,hy,rfl⟩ ⟨x,hx,rfl⟩ (by omega) he
  exact ⟨hk,Int.ofNat_inj.mp ha',Int.ofNat_inj.mp hb'⟩

end Erdos39.JointLiftRanks
