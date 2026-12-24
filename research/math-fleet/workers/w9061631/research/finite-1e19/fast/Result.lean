import SierpinskiCompute19Fast.Shard00
import SierpinskiCompute19Fast.Shard01
import SierpinskiCompute19Fast.Shard02
import SierpinskiCompute19Fast.Shard03
import SierpinskiCompute19Fast.Shard04
import SierpinskiCompute19Fast.Shard05
import SierpinskiCompute19Fast.Shard06
import SierpinskiCompute19Fast.Shard07
import SierpinskiCompute19Fast.Shard08
import SierpinskiCompute19Fast.Shard09
import SierpinskiCompute19Fast.Shard10
import SierpinskiCompute19Fast.Shard11
import SierpinskiCompute19Fast.Shard12
import SierpinskiCompute19Fast.Shard13
import SierpinskiCompute19Fast.Shard14
import SierpinskiCompute19Fast.Shard15
import SierpinskiCompute19Fast.Shard16
import SierpinskiCompute19Fast.Shard17
import SierpinskiCompute19Fast.Shard18
import SierpinskiCompute19Fast.Shard19

/-! Combined Sierpiński 10^19 covering theorem and ordered witness assembly. -/

namespace SierpinskiBitmapRange19

private lemma append_all {a b : List ℕ} {p : ℕ → Bool}
    (ha : a.all p = true) (hb : b.all p = true) : (a ++ b).all p = true := by
  rw [List.all_append, ha, hb]; rfl

private lemma residues_eq_shards : residues = shardList00 ++ shardList01 ++ shardList02 ++ shardList03 ++ shardList04 ++ shardList05 ++ shardList06 ++ shardList07 ++ shardList08 ++ shardList09 ++ shardList10 ++ shardList11 ++ shardList12 ++ shardList13 ++ shardList14 ++ shardList15 ++ shardList16 ++ shardList17 ++ shardList18 ++ shardList19 := by decide +kernel

private theorem all_chunks : residues.all (scan restMasks prefixMod) = true := by
  rw [residues_eq_shards]
  exact append_all shard00_ok (append_all shard01_ok (append_all shard02_ok (append_all shard03_ok (append_all shard04_ok (append_all shard05_ok (append_all shard06_ok (append_all shard07_ok (append_all shard08_ok (append_all shard09_ok (append_all shard10_ok (append_all shard11_ok (append_all shard12_ok (append_all shard13_ok (append_all shard14_ok (append_all shard15_ok (append_all shard16_ok (append_all shard17_ok (append_all shard18_ok (shard19_ok)))))))))))))))))))

lemma checked_good {n : ℕ} (hn : n ≤ bound) (hbase : n%278460 = 1)
    (hp : SierpinskiFiniteRange19.passes (headMasks++tailMasks) n = true) :
    SierpinskiFiniteRange19.good n = true := by
  have heq : prefixMasks++restMasks = headMasks := List.take_append_drop 3 headMasks
  have hp' : SierpinskiFiniteRange19.passes (prefixMasks++(restMasks++tailMasks)) n = true := by
    simpa only [← List.append_assoc,heq] using hp
  have hpos : ∀ e ∈ prefixMasks, 0 < e.1 := by
    have h : prefixMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he; exact of_decide_eq_true (List.all_eq_true.mp h e he)
  have hmem : n%prefixMod ∈ residues := by
    apply walk_sound n (restMasks++tailMasks) prefixMod (fun r => decide (r ∈ residues))
      (n%prefixMod ∈ residues) (fun r hm _ hc => ?_) prefixMasks 278460 1
      (by decide) (by decide) hpos (by decide +kernel) prefix_checked hbase hp'
    simpa only [hm] using (of_decide_eq_true hc)
  have hrest : SierpinskiFiniteRange19.passes (restMasks++tailMasks) n = true := by
    have hsplit : SierpinskiFiniteRange19.passes prefixMasks n = true ∧
        SierpinskiFiniteRange19.passes (restMasks++tailMasks) n = true := by
      simpa only [SierpinskiFiniteRange19.passes,List.all_append,Bool.and_eq_true] using hp'
    exact hsplit.2
  have hpos' : ∀ e ∈ restMasks, 0 < e.1 := by
    have h : restMasks.all (fun e => decide (0 < e.1)) = true := by decide +kernel
    intro e he; exact of_decide_eq_true (List.all_eq_true.mp h e he)
  exact scan_sound n hn restMasks prefixMod (n%prefixMod) (by decide)
    (Nat.mod_lt _ (by decide)) hpos' (by decide +kernel)
    (List.all_eq_true.mp all_chunks _ hmem) rfl hrest

lemma finite_solution (P : ℕ → Prop)
    (hdiv : ∀ d n : ℕ, 0 < n → d ∣ n → P d → P n)
    (hout : ∀ p : ℕ, p.Prime → p%278460 ≠ 1 → P p)
    (hfilter : ∀ p : ℕ, p.Prime → p%278460 = 1 → ¬ P p →
      SierpinskiFiniteRange19.passes (headMasks++tailMasks) p = true)
    (htype : ∀ p a d f : ℕ, 0 < p → 0 < a → 0 < d → 0 < f →
      f ∣ 5*a^2*d+1 → 5*a*d ∣ p+f → P p) :
    ∀ n : ℕ, 2 ≤ n → n ≤ bound → P n := by
  intro n hn hN
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  apply hdiv p n (by omega) hpn
  by_cases hbase : p%278460 = 1
  · by_contra hnone
    have hpass := hfilter p hp hbase hnone
    have hpN : p ≤ bound := (Nat.le_of_dvd (by omega : 0 < n) hpn).trans hN
    have hg := checked_good hpN hbase hpass
    obtain ⟨a,d,f,ha,hd,hf,hfac,hnum⟩ := SierpinskiFiniteRange19.good_prime hp hg
    exact hnone (htype p a d f hp.pos ha hd hf hfac hnum)
  · exact hout p hp hbase

end SierpinskiBitmapRange19

theorem SierpinskiRangeNineteen : ∀ n : ℕ, 2 ≤ n → n ≤ 10000000000000000000 →
    SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition n := by
  apply SierpinskiBitmapRange19.finite_solution SierpinskiEgyptianFractionConjecture.HasSierpinskiDecomposition
  · intro d n hn hd h; exact FiveTrial.of_divisor hn hd h
  · intro p hp hbase; exact FiveTrial.prime_outside_stewart hp hbase
  · intro p hp hbase hnone
    have hmask := NestedFiveTrial.surviving_masks hp hbase hnone
    simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at hmask
    simp only [SierpinskiFiniteRange19.passes,SierpinskiBitmapRange19.headMasks,SierpinskiBitmapRange19.tailMasks,
      List.cons_append,List.nil_append,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
    tauto
  · intro p a d f hp ha hd hf hfac hnum
    exact FiveTrial.Cover.SierpinskiTrial.of_typeI (B := a+d) hp
      ⟨a,d,f,ha,by omega,hd,by omega,hf,hfac,hnum⟩

namespace SierpinskiBitmapRange19

/-- All 25 canonical masks and a single congruence suffice for these bounded,
ordered witnesses throughout the finite interval; no primality test is needed. -/
theorem ordered_window {p : ℕ} (hl : 128952810 < p) (hu : p ≤ bound)
    (base : p%278460 = 1)
    (masks : SierpinskiFiniteRange19.passes (headMasks++tailMasks) p = true) :
    ∃ x y z u w : ℕ, 0<x ∧ x<y ∧ y<z ∧ 5*x*y*z=p*(x*y+x*z+y*z) ∧
      p<5*x ∧ 5*x≤3*p ∧ u ∣ x ∧ w ∣ x ∧ (5*x-p) ∣ u+p*w := by
  have good := checked_good hu base masks
  obtain ⟨a,d,f,ha,hd,hf,hdiv,hnum,hsize,hoff⟩ :=
    SierpinskiFiniteRange19.bounded_parameters (by omega) good
  obtain ⟨e,he⟩ := hdiv
  obtain ⟨v,hv⟩ := hnum
  obtain ⟨xx,xy,yz,below,above,offset,dv,da,weight,fraction⟩ :=
    SierpinskiTypeIRange19.ordered_certificate ha hd hf hv he.symm (hsize.trans_lt hl) (by omega)
  refine ⟨_,_,_,v,a,xx,xy,yz,fraction,below,above,dv,da,?_⟩
  rw [offset]
  exact ⟨v*e-a,weight⟩

end SierpinskiBitmapRange19
