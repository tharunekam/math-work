prelude
import WitegTerminalEuler
import WitegGenuineDispatch
import WitegHiddenSum
import WitegTerminalProduct

namespace WitegOrdinaryTerminals
open WitegForest ConfigBudget WitegGenuineDispatch
open WitegTagCancellation WitegRefinedPrices

/-- Every permitted bounded smooth successor occurs in the executable terminal list. -/
theorem bounded_mem {w e k i p : Nat} (mode : Mode) (hk : 0<k) (hK : k≤kLimit (2^e))
    (hI : i≤iLimit w (2^e)) (form : p+1=2^k*w^i)
    (permitted : WitegDonorFilter.permitted w p=true) : p∈(makeConfig w e mode).terminals := by
  change p∈(List.range (kLimit (2^e))).flatMap (fun t => (powers w (2^e)).filterMap fun wi =>
    let n := 2^(t+1)*wi-1
    if WitegDonorFilter.permitted w n then some n else none)
  apply List.mem_flatMap.mpr
  refine ⟨k-1,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨w^i,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,?_⟩
  simp only [show k-1+1=k by omega,←form,Nat.add_sub_cancel,permitted,↓reduceIte]

def possible (w e L : Nat) := (makeConfig w e .ordinary).terminals.filter (fun p => decide (L≤p))
def hidden (w e L : Nat) (stripped : Nat → Nat) (ps : List Nat) :=
  (ps.filter (fun p => decide (stripped p=1))).filter (fun p => !(possible w e L).contains p)

/-- Every genuine unlisted terminal at an ordinary search state fits in the
three omitted strips. This statement is uniform in the row prime and cutoff. -/
theorem mass {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .ordinary).valid=true) (hz : 2^e≤z) (strict : d<m)
    (live : Live (makeConfig w e .ordinary) z m d stripped s ps) :
    WitegTerminalEuler.mass (hidden w e (lowerAt s) stripped ps) ≤
    BudgetGeometric.budget (kLimit (2^e)) (iLimit w (2^e)) (1/(w:Rat)) (1/((2^e:Nat):Rat)) := by
  let c := makeConfig w e .ordinary
  have guards := (valid_iff w e .ordinary).mp ok
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  apply WitegHiddenSum.hidden_mass guards.1 guards.2.1 hz ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
  intro p h
  obtain ⟨hm,miss⟩ := List.mem_filter.mp h
  obtain ⟨hp,strip⟩ := List.mem_filter.mp hm
  have zero : stripped p=1 := of_decide_eq_true strip
  have notListed : p∉possible w e (lowerAt s) := by simpa using miss
  have cutoff : lowerAt s ≤ p := WitegBalanceJump.covers live.balance strict (by decide)
    (fun q hq => (live.ground q hq).1) p hp
  have off : p∉c.terminals := fun member => notListed (List.mem_filter.mpr ⟨member,decide_eq_true cutoff⟩)
  obtain ⟨_,perm,k,i,j,hk,_,representation⟩ := live.ground p hp
  change p+1=2^k*(w^i*(z^j*stripped p)) at representation
  have form : p+1=2^k*(w^i*z^j) := by simpa only [zero,Nat.mul_one] using representation
  refine ⟨(k-1,i,j),?_,?_⟩
  · change p+1=2^(k-1+1)*(w^i*z^j)
    simpa only [show k-1+1=k by omega] using form
  · change 0<j ∨ iLimit w (2^e)<i ∨ kLimit (2^e)≤k-1
    by_cases hj : j=0
    · by_cases hi : i≤iLimit w (2^e)
      · by_cases hK : k≤kLimit (2^e)
        · exact False.elim (off (bounded_mem .ordinary hk hK hi
            (by simpa only [hj,Nat.pow_zero,Nat.mul_one] using form) perm))
        · omega
      · omega
    · omega

private theorem catalog_product (xs : List Nat) :
    Fraction.ratProduct (xs.map ceiling) = product cap xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,Fraction.ratProduct,product,ih,Fraction.value_eq_div,ceiling,cap]

/-- The actual ordinary-mode terminal multiplier bounds the complete genuine
endpoint product, including every prime beyond the finite enumerated rectangle. -/
theorem endpoints {w e z m d : Nat} {s : State} {ps : List Nat} {stripped : Nat→Nat}
    (ok : (makeConfig w e .ordinary).valid=true) (hz : 2^e≤z) (strict : d<m)
    (live : Live (makeConfig w e .ordinary) z m d stripped s ps) :
    product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
      Fraction.value (terminalCap (makeConfig w e .ordinary) (lowerAt s)) := by
  let c := makeConfig w e .ordinary
  have L2 : 2≤lowerAt s := Nat.le_trans (by have := live.large; omega) (Nat.le_max_left ..)
  have vc (p) (h : p∈possible w e (lowerAt s)) : 1<p :=
    Nat.le_trans L2 (of_decide_eq_true (List.mem_filter.mp h).2)
  have nd : ps.Nodup := live.pool.sublist (List.sublist_append_right s.tags ps)
  have mh := mass ok hz strict live
  have main := WitegTerminalEuler.endpoint_bound stripped ps (possible w e (lowerAt s)) w e .ordinary ok nd
    (fun p hp => live.sizes p (List.mem_append_right _ hp)) vc (by
      simpa only [hidden,BudgetGeometric.correctionValue,Rat.sub_eq_add_neg,Rat.neg_zero,Rat.add_zero] using mh)
  have pos := corrected_budget w e .ordinary ok
  change _ ≤ Fraction.value (terminalCap c (lowerAt s))
  rw [(terminalCap_value c L2 pos.1).2,catalog_product,Rat.mul_comm]
  exact main

#print axioms bounded_mem
#print axioms mass
#print axioms catalog_product
#print axioms endpoints
end WitegOrdinaryTerminals
