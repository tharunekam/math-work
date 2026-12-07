import PairRows53
import GramRows53
import Certificate53Records

namespace Erdos28.Sparse53.Cert53

set_option maxRecDepth 10000

open SpectralTable.Certificate53

def checkIndex : Axis → ℕ → Bool
  | .sum,n => decide (n≤656)
  | .diff,n => decide (1≤n ∧ n≤328)

theorem checkedIndex (axis : Axis) (n : ℕ) (ok : checkIndex axis n=true) : boundedIndex axis n := by
  cases axis with
  | sum =>
      change n≤656
      change decide (n≤656)=true at ok
      exact of_decide_eq_true ok
  | diff =>
      change 1≤n ∧ n≤328
      change decide (1≤n ∧ n≤328)=true at ok
      exact of_decide_eq_true ok

def recordOK : Record → Bool
  | (.card,_) | (.mass,_) | (.dmass,_) | (.odd,_) | (.m1,_) | (.m2,_) => true
  | (.one s,_) => decide (s≤656)
  | (.parity s,_) => decide (s≤656 ∧ s%2=0)
  | (.quad h _,w) => decide (h≤328 ∧ w≤0)
  | (.fixed axis n,w) | (.pair axis n _ _,w) => checkIndex axis n && decide (w≤0)
  | (.five c,w) => decide (c.length=5 ∧ w≤0)
  | (.spectrum i y,w) => decide (i<24 ∧ y=center (tableKey i) ∧ w≤0)

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem records_checked : ledger.all recordOK = true := by decide

theorem row_valid (T : Finset ℕ) (ht : Hyp T) (r : Record) (ok : recordOK r=true) :
    (weighted tables r).Valid (actual T) := by
  rcases r with ⟨tag,w⟩
  cases tag with
  | card => exact Weighted.of_eq _ _ (card_row tables T ht)
  | one s => exact Weighted.of_eq _ _ (one_row tables s (of_decide_eq_true ok) T ht)
  | parity s =>
      have p : s≤656 ∧ s%2=0 := of_decide_eq_true ok
      exact Weighted.of_eq _ _ (parity_row tables s p.1 p.2 T ht)
  | mass => exact Weighted.of_eq _ _ (mass_row tables T ht)
  | dmass => exact Weighted.of_eq _ _ (dmass_row tables T ht)
  | odd => exact Weighted.of_eq _ _ (odd_row tables T ht)
  | m1 => exact Weighted.of_eq _ _ (m1_row tables T ht)
  | m2 => exact Weighted.of_eq _ _ (m2_row tables T ht)
  | quad p j =>
      have jj : p≤328 ∧ w≤0 := of_decide_eq_true ok
      exact Weighted.of_upper _ _ jj.2 (quad_row tables p j jj.1 T)
  | fixed axis n =>
      have hh : checkIndex axis n=true ∧ w≤0 := by
        simpa only [recordOK,Bool.and_eq_true,decide_eq_true_eq] using ok
      exact Weighted.of_upper _ _ hh.2
        (fixed_row tables T ht axis n (checkedIndex axis n hh.1))
  | pair axis n side mask =>
      have hh : checkIndex axis n=true ∧ w≤0 := by
        simpa only [recordOK,Bool.and_eq_true,decide_eq_true_eq] using ok
      exact Weighted.of_upper _ _ hh.2
        (pair_row tables T ht axis n mask (checkedIndex axis n hh.1) side)
  | five c =>
      have p : c.length=5 ∧ w≤0 := of_decide_eq_true ok
      exact Weighted.of_upper _ _ p.2 (five_row T ht c)
  | spectrum i y =>
      have p : i<24 ∧ y=center (tableKey i) ∧ w≤0 := of_decide_eq_true ok
      exact Weighted.of_upper _ _ p.2.2 (spectrum_row T ht i y p.2.1)

def NumericGap : Prop :=
  -(10^26 : ℤ)*2809 < (run (initial (10^26) objective) (ledger.map (weighted tables))).rhs +
    (run (initial (10^26) objective) (ledger.map (weighted tables))).coeff.boxMin lo hi

theorem no_53_of_gap (gap : NumericGap) (T : Finset ℕ) (h : Hyp T) : False := by
  refine exclude_exact (10^26) objective (ledger.map (weighted tables)) lo hi (actual T)
    (-2809) (actual_boxes T h) ?_ (objective_value T h) ?_
  · intro w hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    exact row_valid T h r (List.all_eq_true.mp records_checked r hr)
  · change -(10^26 : ℤ)*2809 < _ at gap
    convert gap using 1 <;> ring

end Erdos28.Sparse53.Cert53

#print axioms Erdos28.Sparse53.Cert53.no_53_of_gap
#print axioms Erdos28.Sparse53.Cert53.records_checked
