import Alternative41Seeds
import Force8191ForestSupport

namespace Alternative41Forest

open Alternative41Seeds Force8191Forest Force8191ForestSupport

def occupied : List Nat := [3,5,7,13]

private def witness (q k : Nat) := match q,k with
  | 41983, 2 => 5
  | 41983, 4 => 3
  | 41983, 8 => 11
  | 41983, 16 => 3
  | 41983, 22 => 3
  | 131071, 2 => 11
  | 131071, 4 => 3
  | 131071, 8 => 13
  | 131071, 16 => 3
  | 131071, 22 => 3
  | 166783, 2 => 5
  | 166783, 4 => 3
  | 166783, 8 => 7
  | 166783, 16 => 3
  | 166783, 22 => 3
  | 541363, 2 => 5
  | 541363, 4 => 3
  | 541363, 8 => 17
  | 541363, 16 => 3
  | 541363, 22 => 3
  | 671743, 2 => 5
  | 671743, 4 => 3
  | 671743, 8 => 31
  | 671743, 16 => 3
  | 671743, 22 => 3
  | 524221, 2 => 17
  | 524221, 4 => 3
  | 524221, 8 => 41
  | 524221, 16 => 3
  | 524221, 22 => 3
  | 1048573, 2 => 5
  | 1048573, 4 => 3
  | 1048573, 8 => 7
  | 1048573, 16 => 3
  | 1048573, 22 => 3
  | 2096893, 2 => 5
  | 2096893, 4 => 3
  | 2096893, 8 => 7
  | 2096893, 16 => 3
  | 2096893, 22 => 3
  | _, _ => 0

private def valid (q k : Nat) : Bool :=
  let d := witness q k
  (occupied.any fun z => decide (z ∣ k)) ||
    decide (1 < d ∧ d < k*q-1 ∧ (k*q-1)%d=0)

private theorem blocked_table :
    small.all (fun q => (List.range 15).all (fun j => valid q (2*(j+1)))) = true := by decide +kernel

private theorem witness32 {p q k : Nat} (smallq : q ∈ small) (hk : 0 < k) (ev : k%2=0)
    (fac : p+1=k*q) (prime : ∀ d, 1<d → d<p → p%d≠0)
    (ban : ∀ z ∈ occupied, ¬z ∣ p+1) : 32 ≤ k := by
  by_cases large : 32 ≤ k
  · exact large
  · have row := List.all_eq_true.mp blocked_table q smallq
    have j : k/2-1 < 15 := by omega
    have cell := List.all_eq_true.mp row (k/2-1) (List.mem_range.mpr j)
    have eq : 2*(k/2-1+1)=k := by omega
    rw [eq] at cell
    simp only [valid, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at cell
    rcases cell with ⟨z,hz,dv⟩ | ⟨hlo,hhi,hmod⟩
    · exact False.elim (ban z hz (fac ▸ Nat.dvd_mul_right_of_dvd dv q))
    · have hit : k*q-1=p := by omega
      rw [hit] at hhi hmod
      exact False.elim (prime _ hlo hhi hmod)

private theorem ratio {p q k S : Nat} {w : Nat → Nat} (hq : 1 < q)
    (hpw : (p-1)*w p=S) (hqw : (q-1)*w q=S) (hstep : k*(q-1) ≤ p-1) : k*w p ≤ w q := by
  apply Nat.le_of_mul_le_mul_left (c := q-1) _ (by omega)
  calc
    _ = (k*(q-1))*w p := by ac_rfl
    _ ≤ (p-1)*w p := Nat.mul_le_mul_right _ hstep
    _ = (q-1)*w q := hpw.trans hqw.symm

private theorem medium_double : medium.all (fun q => decide (2*q-1 ∈ small)) = true := by decide
private theorem coeff_le (p : Nat) : coeff p ≤ 64 := by
  unfold coeff
  split <;> first | decide | split <;> decide

private theorem edge_charge {p q S : Nat} {w : Nat → Nat}
    (hp : 2 < p) (hq : 2 < q) (pp : ∀ d, 1<d → d<p → p%d≠0)
    (qp : ∀ d, 1<d → d<q → q%d≠0) (hd : q ∣ p+1)
    (ban : ∀ z ∈ occupied, ¬z ∣ p+1) (hpw : (p-1)*w p=S) (hqw : (q-1)*w q=S) :
    coeff p*w p + 32*w q ≤ coeff q*w q := by
  obtain ⟨k,hk⟩ := hd
  have fac : p+1=k*q := by simpa [Nat.mul_comm] using hk
  have kp : 0<k := by by_cases h : k=0; simp [h] at hk; omega
  have op := pp 2 (by decide) hp
  have oq := qp 2 (by decide) hq
  have eq : q%2=1 := by omega
  have ev : k%2=0 := by
    have zz : (p+1)%2=0 := by omega
    rw [hk,Nat.mul_mod,eq,Nat.one_mul,Nat.mod_mod] at zz
    exact zz
  have rel (m : Nat) (hm : 2≤m) (hkm : m≤k) : m*w p ≤ w q := by
    apply ratio (by omega : 1<q) hpw hqw
    have ml : m*q ≤ p+1 := by rw [fac]; exact Nat.mul_le_mul_right _ hkm
    have ee : m*(q-1)+m=m*q := by
      calc
        _ = m*((q-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = _ := by rw [Nat.sub_add_cancel (by omega)]
    omega
  have top := Nat.mul_le_mul_right (w p) (coeff_le p)
  by_cases sq : q ∈ small
  · have rr := rel 32 (by decide) (witness32 sq kp ev fac pp ban)
    rw [show coeff q=34 by simp [coeff,sq]]
    omega
  · by_cases mq : q ∈ medium
    · rw [show coeff q=49 by simp [coeff,sq,mq]]
      by_cases tw : k=2
      · have ps : p∈small := by
          have via := of_decide_eq_true (List.all_eq_true.mp medium_double q mq)
          have v : 2*q-1=p := by rw [tw] at fac; omega
          rwa [v] at via
        rw [show coeff p=34 by simp [coeff,ps]]
        have rr := rel 2 (by decide) (by omega)
        omega
      · have rr := rel 4 (by decide) (by omega)
        omega
    · rw [show coeff q=64 by simp [coeff,sq,mq]]
      have rr := rel 2 (by decide) (by omega)
      omega

private noncomputable def child (V : List Nat) (p : Nat) : Nat := by
  classical
  exact if h : ∃ q ∈ V, q ∣ p+1 then Classical.choose h else 0

private theorem child_spec (V : List Nat) (p : Nat) (h : ¬isLeaf V p = true) :
    child V p ∈ V ∧ child V p ∣ p+1 := by
  classical
  have ex : ∃ q ∈ V, q ∣ p+1 := by
    by_cases hh : ∃ q ∈ V, q ∣ p+1
    · exact hh
    · apply False.elim ∘ h
      simp only [isLeaf, List.all_eq_true, decide_eq_true_eq]
      exact fun q hq hd => hh ⟨q,hq,hd⟩
  simpa only [child, dif_pos ex] using Classical.choose_spec ex

private theorem map_inj_nodup (f : Nat → Nat) (xs : List Nat) (nd : xs.Nodup)
    (hinj : ∀ p ∈ xs, ∀ r ∈ xs, f p = f r → p=r) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons p xs ih =>
    obtain ⟨noP, nd'⟩ := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    constructor
    · intro hp
      obtain ⟨q,hq,he⟩ := List.mem_map.mp hp
      have eq := hinj q (List.mem_cons_of_mem _ hq) p (List.mem_cons_self ..) he
      exact noP (eq ▸ hq)
    · exact ih nd' (fun q hq r hr => hinj q (List.mem_cons_of_mem _ hq) r (List.mem_cons_of_mem _ hr))

private theorem scaled_total (w : Nat → Nat) (xs : List Nat) :
    total (fun p => 32*w p) xs = 32*total w xs := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    change 32*w p + total (fun p => 32*w p) ps = 32*(w p + total w ps)
    rw [ih, Nat.mul_add]

private theorem total_perm {xs ys : List Nat} (f : Nat → Nat) (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (f a + ·) ih
  | swap x y zs => simp [total, Nat.add_left_comm]
  | trans _ _ hh hk => exact hh.trans hk

/-- The three local edge rates imply the aggregate leaf-charge bound for
any finite support satisfying the registered odd-prime supplier laws. -/
theorem charge_bound (V : List Nat) (nd : V.Nodup) (large : ∀ p ∈ V, 2<p)
    (prime : ∀ p ∈ V, ∀ d, 1<d → d<p → p%d≠0)
    (ban : ∀ p ∈ V, ∀ z ∈ occupied, ¬ z ∣ p+1)
    (unique : ∀ q ∈ V, ∀ p ∈ V, ∀ r ∈ V, q ∣ p+1 → q ∣ r+1 → p=r) :
    32*(V.map (fun p => denominator V/(p-1))).sum ≤
      ((leaves V).map (fun p => coeff p*(denominator V/(p-1)))).sum := by
  let R := V.filter (fun x => !(isLeaf V x))
  let w := fun p => denominator V/(p-1)
  have perm : (leaves V ++ R).Perm V := List.filter_append_perm .. 
  have get (p : Nat) (hp : p ∈ R) : child V p ∈ V ∧ child V p ∣ p+1 :=
    child_spec V p (by simpa using (List.mem_filter.mp hp).2)
  have incl (p : Nat) (hp : p ∈ R) : p ∈ V := (List.mem_filter.mp hp).1
  have rn : R.Nodup := nd.sublist (List.filter_sublist ..)
  have inj : (R.map (child V)).Nodup := map_inj_nodup _ _ rn (by
    intro p hp r hr eq
    have pp := get p hp
    have rr := get r hr
    exact unique (child V p) pp.1 p (incl p hp) r (incl r hr) pp.2 (eq ▸ rr.2))
  have ans := charge (leaves V) R (child V) (fun p => 32*w p) (fun p => coeff p*w p)
    (fun p _ => by
      have cw : 32≤coeff p := by unfold coeff; split <;> first | decide | split <;> decide
      exact Nat.mul_le_mul_right _ cw)
    (fun p hp => perm.mem_iff.mpr (get p hp).1) inj
    (fun p hp => edge_charge (large p (incl p hp)) (large _ (get p hp).1)
      (prime p (incl p hp)) (prime _ (get p hp).1) (get p hp).2 (ban p (incl p hp))
      (denominator_exact V (incl p hp)) (denominator_exact V (get p hp).1))
  rw [scaled_total, total_perm w perm] at ans
  exact ans

end Alternative41Forest
