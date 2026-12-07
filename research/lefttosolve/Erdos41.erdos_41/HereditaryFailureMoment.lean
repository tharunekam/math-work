module
prelude
public import PaletteFailureFaces

@[expose] public section
namespace Erdos41.HereditaryFailureMoment
open PaletteProductTest PaletteFailureMoment PaletteFailureFaces PalettePeriods

private theorem total_append (f : Panel → Nat) (as bs : List Panel) :
    total f (as++bs)=total f as*total f bs := by
  induction as with
  | nil => simp [total]
  | cons a as ih => simp only [List.cons_append,total,ih,Nat.mul_assoc]

private theorem period_le (as bs : List Panel) (sub : as.Sublist bs) : periods as≤periods bs := by
  induction sub with
  | slnil => exact Nat.le_refl _
  | cons t h ih => exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.zero_lt_succ _))
  | cons_cons t h ih => exact Nat.mul_le_mul_left _ ih

/-- The complete distributional product bound uses actual cyclic memberships
on each individual site, with different failures allowed on every site. -/
theorem product (ps : List Panel) (co : independent ps) (good : ∀p∈ps,0<p.r.a+p.r.b)
    (sites : List Nat) (nd : sites.Nodup) (unique : ListTripleBridge.Unique (fun x => x∈sites))
    (origin R U : Nat) (diam : ∀x∈sites,origin≤x ∧ x≤origin+R)
    (up : 8*R+6*periods ps+4*sites.length^2*periods ps≤U^3) :
    denoms (ps.map test)*(sites.map (weight ((ps.map test).map Test.toAxis))).sum≤U*budget (ps.map test) := by
  have aux (rest chosen : List Panel) (xs : List Nat) (inc : (chosen++rest).Sublist ps)
      (sub : xs.Sublist sites) (valid : ∀p∈chosen,∀x∈xs,Standard p.r x) :
      face (rest.map test) xs (U*total num chosen) (total den chosen) := by
    induction rest generalizing chosen xs with
    | nil =>
      have pick : chosen.Sublist ps := by simpa only [List.append_nil] using inc
      have psLe := period_le chosen ps pick
      have sLe := sub.length_le
      have both : 8*R+6*periods chosen+4*xs.length^2*periods chosen≤U^3 := by
        apply Nat.le_trans _ up
        apply Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 6 psLe) _)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left sLe 2)) psLe
      have xsB : ListTripleBridge.Unique (fun x => x∈xs) := by
        intro u v hu hv
        exact unique u v (fun x hx => sub.subset (hu x hx)) (fun x hx => sub.subset (hv x hx))
      exact linear_subrow chosen (List.Pairwise.sublist pick co)
        (fun p h => good p (pick.subset h)) xs (List.Nodup.sublist sub nd) xsB valid origin R U
        (fun x h => diam x (sub.subset h)) both
    | cons p rest ih =>
      constructor
      · apply ih chosen xs _ sub valid
        exact (((List.Sublist.refl rest).cons p).append_left chosen).trans inc
      · have inner : ((chosen++[p])++rest).Sublist ps := by
          simpa only [List.append_assoc,List.singleton_append] using inc
        let ys := xs.filter (hit p)
        have passed (q : Panel) (hq : q∈chosen++[p]) (x : Nat) (hx : x∈ys) : Standard q.r x := by
          have cond := List.mem_filter.mp hx
          rcases List.mem_append.mp hq with old|last
          · exact valid q old x cond.1
          · have eq : q=p := by simpa only [List.mem_singleton] using last
            subst q
            change (modulus p.r:Int)∣(x:Int)-(p.r.residue x).val
            exact of_decide_eq_true cond.2
        have next := ih (chosen++[p]) ys inner (List.Sublist.trans List.filter_sublist sub) passed
        simpa only [total_append,total,Nat.mul_one,Nat.mul_assoc,test,ys] using next
  have result := moment (ps.map test) sites U 1 (by
    have start := aux ps [] sites (List.Sublist.refl _) (List.Sublist.refl _) (by simp)
    simpa only [total,Nat.mul_one] using start)
  simpa only [Nat.one_mul] using result

end Erdos41.HereditaryFailureMoment
#print axioms Erdos41.HereditaryFailureMoment.product
