import Joined4
import SurvivorTail

/-!
The unchanged-mask test is specific to a segment of odd integers that already excludes
all smaller divisors. The joined rank and cached prime rows retain the original
W844 and @tushargupta-hy definitions.
-/

namespace W844MiddlePartitions4.SurvivorTail

open H2Seg H2Demo H2Middle H2MiddleSweep W844MiddleExact Prepared

theorem unchanged {A S p T : ℕ} (hp : p.Prime) (h3 : 3 ≤ p)
    (ht : Matches T A S p) (bound : T < 2 ^ S)
    (before : p < 2*A+1) (square : 2*(A+S) ≤ p*p) :
    clr A T p (depthOf S p) S = T := by
  have odd := hp.eq_two_or_odd.resolve_left (by omega)
  have len : S+p ≤ p*2^(depthOf S p) :=
    (Nat.lt_mul_div_succ (S+p) hp.pos).le.trans
      (Nat.mul_le_mul_left p (@Nat.lt_log2_self ((S+p)/p)))
  exact W844.SurvivorTail.clear_eq hp.pos before square bound
    (show clr A T p (depthOf S p) S ≤ T from Nat.and_le_left)
    (fun j hj hb => (ht j hj).mp hb) (fun _ hj => testBit_clr odd len hj)

noncomputable def evaluate (y A S : ℕ) : List PrimeRow → ℕ → ℤ
  | [], _ => 0
  | row :: rest, mask =>
    if Nat.ble (row.quotient / (2*A+1)) row.prime then 0 else
      let part := if 17 ≤ row.prime then
        Joined.piece mask row.positive row.negative row.quotient row.lower (y+1) A S else 0
      let next := if row.prime < 2*A+1 ∧ 2*(A+S) ≤ row.prime*row.prime then mask
        else mask &&& (row.pattern >>> ((A + (row.prime+1)/2) % row.prime))
      part + evaluate y A S rest next

theorem evaluate_eq {x y A S P N b : ℕ} (ps : List ℕ) (rough : ℕ) {a mask : ℕ}
    (ha : 3 ≤ a) (hc : Covers a b ps) (ht : Matches mask A S a) (bound : mask < 2^S) :
    evaluate y A S (Prepared.rows x y S P N ps rough) mask =
      Joined.evaluate y A S (Prepared.rows x y S P N ps rough) mask := by
  induction ps generalizing a rough mask with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨hs, he⟩ := hc
    obtain ⟨hp, hap, hpb⟩ := (he p).mp (by simp)
    have later := (List.pairwise_cons.mp hs).1
    have gap (q : ℕ) (hqa : a ≤ q) (hqp : q < p) : ¬q.Prime := by
      intro prime
      rcases List.mem_cons.mp ((he q).mpr ⟨prime,hqa,by omega⟩) with eq | mem
      · omega
      · have := later q mem; omega
    have tail : Covers (p+1) b ps := by
      refine ⟨(List.pairwise_cons.mp hs).2, fun q => ?_⟩
      constructor
      · intro mem
        obtain ⟨pr, _, qb⟩ := (he q).mp (List.mem_cons_of_mem _ mem)
        exact ⟨pr, later q mem, qb⟩
      · rintro ⟨pr, lo, hi⟩
        exact (List.mem_cons.mp ((he q).mpr ⟨pr,by omega,hi⟩)).resolve_left (by omega)
    have matching := skip_spec ht (by omega) hap gap
    let advanced := clr A mask p (depthOf S p) S
    let chosen := if p < 2*A+1 ∧ 2*(A+S) ≤ p*p then mask else advanced
    have same : chosen = advanced := by
      by_cases h : p < 2*A+1 ∧ 2*(A+S) ≤ p*p
      · exact (if_pos h).trans (unchanged hp (by omega) matching bound h.1 h.2).symm
      · exact if_neg h
    have recurse := ih (a := p+1) (mask := advanced) (nextR rough y p) (by omega) tail
      (clear_spec matching hp (by omega)) (lt_of_le_of_lt (show advanced ≤ mask from Nat.and_le_left) bound)
    let term := if 17 ≤ p then Joined.piece mask (P &&& nextR rough y p) (N &&& nextR rough y p)
      (x/p) (y/p+1) (y+1) A S else 0
    let rest := Prepared.rows x y S P N ps (nextR rough y p)
    change (if Nat.ble (x/p/(2*A+1)) p then 0 else term + evaluate y A S rest chosen) =
      (if Nat.ble (x/p/(2*A+1)) p then 0 else term + Joined.evaluate y A S rest advanced)
    rw [same, recurse]

end W844MiddlePartitions4.SurvivorTail

#print axioms W844MiddlePartitions4.SurvivorTail.unchanged
#print axioms W844MiddlePartitions4.SurvivorTail.evaluate_eq
