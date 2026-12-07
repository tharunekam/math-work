import W9061584.Evaluator
import W9061584.StrideSieve

namespace W9061584.Search

open A257926Finite.BitSieve


private def primeRow (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => primeRow lo k ||| (1 <<< primeAt (lo+k))

private def primeRowTree : ℕ → ℕ → ℕ → ℕ
  | 0, lo, n => primeRow lo n
  | d+1, lo, n =>
    let m := n/2
    primeRowTree d lo m ||| primeRowTree d (lo+m) (n-m)

private theorem primeRow_hit (lo n p : ℕ) (h : (primeRow lo n).testBit p = true) :
    ∃ j, lo ≤ j ∧ j < lo+n ∧ primeAt j = p := by
  induction n with
  | zero => simp [primeRow] at h
  | succ k ih =>
    rw [primeRow, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with first | last
    · obtain ⟨j,hj,ht,he⟩ := ih first
      exact ⟨j,hj,by omega,he⟩
    · have hl : primeAt (lo+k) ≤ p := by
        by_contra! bad
        simp [Nat.testBit_shiftLeft,not_le_of_gt bad] at last
      have hh : (1 : ℕ).testBit (p-primeAt (lo+k)) = true := by
        simpa only [Nat.testBit_shiftLeft,decide_eq_true hl,Bool.true_and] using last
      have hz := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh
      exact ⟨lo+k,by omega,by omega,by omega⟩

private theorem primeRowTree_hit (d lo n p : ℕ) (h : (primeRowTree d lo n).testBit p = true) :
    ∃ j, lo ≤ j ∧ j < lo+n ∧ primeAt j = p := by
  induction d generalizing lo n with
  | zero => exact primeRow_hit lo n p h
  | succ d ih =>
    change (primeRowTree d lo (n/2) ||| primeRowTree d (lo+n/2) (n-n/2)).testBit p = true at h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with a | b
    · obtain ⟨j,hj,ht,he⟩ := ih lo (n/2) a
      exact ⟨j,hj,by omega,he⟩
    · obtain ⟨j,hj,ht,he⟩ := ih (lo+n/2) (n-n/2) b
      exact ⟨j,by omega,by omega,he⟩


private def registeredMask0 : ℕ := 0x28828228a2b <<< 2

private theorem registeredMask0_eq : primeRowTree 0 0 14 = registeredMask0 := by decide +kernel

private def registeredMask14 : ℕ := 0x1144041105105041 <<< 47

private theorem registeredMask14_eq : primeRowTree 0 14 14 = registeredMask14 := by decide +kernel

private def registeredMask28 : ℕ := 0x1410441050050440011 <<< 109

private theorem registeredMask28_eq : primeRowTree 0 28 14 = registeredMask28 := by decide +kernel

private def registeredMask42 : ℕ := 0x1041005045100100145 <<< 191

private theorem registeredMask42_eq : primeRowTree 0 42 14 = registeredMask42 := by decide +kernel

private def registeredMask56 : ℕ := 0x140104001144001005105 <<< 269

private theorem registeredMask56_eq : primeRowTree 0 56 14 = registeredMask56 := by decide +kernel

private def registeredMask70 : ℕ := 0x140140101101044104041 <<< 353

private theorem registeredMask70_eq : primeRowTree 0 70 14 = registeredMask70 := by decide +kernel

private def registeredMask84 : ℕ := 0x400411011010011440411 <<< 439

private theorem registeredMask84_eq : primeRowTree 0 84 14 = registeredMask84 := by decide +kernel

private def registeredMask98 : ℕ := 0x41050410041410401040001 <<< 523

private theorem registeredMask98_eq : primeRowTree 0 98 14 = registeredMask98 := by decide +kernel

private def registeredMask112 : ℕ := 0x1004041100141045004005 <<< 617

private theorem registeredMask112_eq : primeRowTree 0 112 14 = registeredMask112 := by decide +kernel

private def registeredMask126 : ℕ := 0x10010040011011040441040401 <<< 709

private theorem registeredMask126_eq : primeRowTree 0 126 14 = registeredMask126 := by decide +kernel

private def registeredMask140 : ℕ := 0x11440011440010051401 <<< 811

private theorem registeredMask140_eq : primeRowTree 0 140 14 = registeredMask140 := by decide +kernel

private def registeredMask154 : ℕ := 0x41010411000410440401011 <<< 907

private theorem registeredMask154_eq : primeRowTree 0 154 14 = registeredMask154 := by decide +kernel

private def registeredMask168 : ℕ := 0x440001050050041401411 <<< 1009

private theorem registeredMask168_eq : primeRowTree 0 168 14 = registeredMask168 := by decide +kernel

private def registeredMask182 : ℕ := 0x10410040401400001041010411 <<< 1093

private theorem registeredMask182_eq : primeRowTree 0 182 14 = registeredMask182 := by decide +kernel

private def registeredMask196 : ℕ := 0x50450000401001050411001 <<< 1201

private theorem registeredMask196_eq : primeRowTree 0 196 14 = registeredMask196 := by decide +kernel

private def registeredMask210 : ℕ := 0x440010040001010410000000041400451 <<< 1297

private theorem registeredMask210_eq : primeRowTree 0 210 15 = registeredMask210 := by decide +kernel

private def registeredMask225 : ℕ := 0x411450040041440411 <<< 1429

private theorem registeredMask225_eq : primeRowTree 0 225 14 = registeredMask225 := by decide +kernel

private def registeredMask239 : ℕ := 0x1044001101101044100101001 <<< 1511

private theorem registeredMask239_eq : primeRowTree 0 239 14 = registeredMask239 := by decide +kernel

private def registeredMask253 : ℕ := 0x10051000001441000010041411 <<< 1609

private theorem registeredMask253_eq : primeRowTree 0 253 14 = registeredMask253 := by decide +kernel

private def registeredMask267 : ℕ := 0x40040100144100004104101005 <<< 1721

private theorem registeredMask267_eq : primeRowTree 0 267 14 = registeredMask267 := by decide +kernel

private def registeredMask281 : ℕ := 0x50000410400401451040010001 <<< 1831

private theorem registeredMask281_eq : primeRowTree 0 281 14 = registeredMask281 := by decide +kernel

private def registeredMask295 : ℕ := 0x40140104045104041000005 <<< 1949

private theorem registeredMask295_eq : primeRowTree 0 295 14 = registeredMask295 := by decide +kernel

private def registeredMask309 : ℕ := 0x11050001400401450010401 <<< 2053

private theorem registeredMask309_eq : primeRowTree 0 309 14 = registeredMask309 := by decide +kernel

private def registeredMask323 : ℕ := 0x50001011400040411000001000040401 <<< 2143

private theorem registeredMask323_eq : primeRowTree 0 323 14 = registeredMask323 := by decide +kernel

private def registeredMask337 : ℕ := 0x4001044141000005001104101 <<< 2273

private theorem registeredMask337_eq : primeRowTree 0 337 14 = registeredMask337 := by decide +kernel

private def registeredMask351 : ℕ := 0x40400411000410400411051 <<< 2377

private theorem registeredMask351_eq : primeRowTree 0 351 14 = registeredMask351 := by decide +kernel

private def registeredMask365 : ℕ := 0x10001400400001050440401000040000011 <<< 2473

private theorem registeredMask365_eq : primeRowTree 0 365 14 = registeredMask365 := by decide +kernel

private def registeredMask379 : ℕ := 0x411441040450040010011 <<< 2617

private theorem registeredMask379_eq : primeRowTree 0 379 14 = registeredMask379 := by decide +kernel

private def registeredMask393 : ℕ := 0x41400401000440401401051 <<< 2707

private theorem registeredMask393_eq : primeRowTree 0 393 14 = registeredMask393 := by decide +kernel

private def registeredMask407 : ℕ := 0x1041004040001104041100040005 <<< 2801

private theorem registeredMask407_eq : primeRowTree 0 407 14 = registeredMask407 := by decide +kernel

private def registeredMask421 : ℕ := 0x1000440401400000050411000400401 <<< 2917

private theorem registeredMask421_eq : primeRowTree 0 421 14 = registeredMask421 := by decide +kernel

private def registeredMask435 : ℕ := 0x100144000001000140100001044004100101 <<< 3041

private theorem registeredMask435_eq : primeRowTree 0 435 15 = registeredMask435 := by decide +kernel

private def registeredMask450 : ℕ := 0x50000001001450000040440410011 <<< 3187

private theorem registeredMask450_eq : primeRowTree 0 450 14 = registeredMask450 := by decide +kernel

private def registeredMask464 : ℕ := 0x1400050050011001411041 <<< 3307

private theorem registeredMask464_eq : primeRowTree 0 464 14 = registeredMask464 := by decide +kernel

private def registeredMask478 : ℕ := 0x1004100101000005144040004000041 <<< 3407

private theorem registeredMask478_eq : primeRowTree 0 478 14 = registeredMask478 := by decide +kernel

private def registeredMask492 : ℕ := 0x11040010050040050041411 <<< 3529

private theorem registeredMask492_eq : primeRowTree 0 492 14 = registeredMask492 := by decide +kernel

private def registeredMask506 : ℕ := 0x101004044100045001000104101 <<< 3623

private theorem registeredMask506_eq : primeRowTree 0 506 14 = registeredMask506 := by decide +kernel

private def registeredMask520 : ℕ := 0x440010050000411000401410000041 <<< 3733

private theorem registeredMask520_eq : primeRowTree 0 520 14 = registeredMask520 := by decide +kernel

private def registeredMask534 : ℕ := 0x440050450440001011000401 <<< 3853

private theorem registeredMask534_eq : primeRowTree 0 534 14 = registeredMask534 := by decide +kernel

private def registeredMask548 : ℕ := 0x10400041400001050411400400001 <<< 3967

private theorem registeredMask548_eq : primeRowTree 0 548 14 = registeredMask548 := by decide +kernel

private def registeredMask562 : ℕ := 0x1004000004000144001045000100105 <<< 4091

private theorem registeredMask562_eq : primeRowTree 0 562 14 = registeredMask562 := by decide +kernel

private def registeredMask576 : ℕ := 0x101040140141005005005 <<< 4217

private theorem registeredMask576_eq : primeRowTree 0 576 14 = registeredMask576 := by decide +kernel

private def registeredMask590 : ℕ := 0x1040001400400410000401040401401 <<< 4327

private theorem registeredMask590_eq : primeRowTree 0 590 14 = registeredMask590 := by decide +kernel

private def registeredMask604 : ℕ := 0x4005000001144100040140001041 <<< 4451

private theorem registeredMask604_eq : primeRowTree 0 604 14 = registeredMask604 := by decide +kernel

private def registeredMask618 : ℕ := 0x401041411400040001041010001 <<< 4567

private theorem registeredMask618_eq : primeRowTree 0 618 14 = registeredMask618 := by decide +kernel

private def registeredMask632 : ℕ := 0x1045100000101000044140001001001 <<< 4679

private theorem registeredMask632_eq : primeRowTree 0 632 14 = registeredMask632 := by decide +kernel

private def registeredMask646 : ℕ := 0x11400401040010010401000000040011001 <<< 4801

private theorem registeredMask646_eq : primeRowTree 0 646 14 = registeredMask646 := by decide +kernel

private def registeredMask660 : ℕ := 0x1000140141104100045004101 <<< 4943

private theorem registeredMask660_eq : primeRowTree 0 660 15 = registeredMask660 := by decide +kernel

private def registeredMask675 : ℕ := 0x1100041000000104105001044000101 <<< 5051

private theorem registeredMask675_eq : primeRowTree 0 675 14 = registeredMask675 := by decide +kernel

private def registeredMask689 : ℕ := 0x10400050400400000451000040040401 <<< 5179

private theorem registeredMask689_eq : primeRowTree 0 689 14 = registeredMask689 := by decide +kernel

private def registeredMask703 : ℕ := 0x4005104041041000000044001004001 <<< 5309

private theorem registeredMask703_eq : primeRowTree 0 703 14 = registeredMask703 := by decide +kernel

private def registeredMask717 : ℕ := 0x41400450000450400001051 <<< 5437

private theorem registeredMask717_eq : primeRowTree 0 717 14 = registeredMask717 := by decide +kernel

private def registeredMask731 : ℕ := 0x45105000100000001004044104000001 <<< 5531

private theorem registeredMask731_eq : primeRowTree 0 731 14 = registeredMask731 := by decide +kernel

private def registeredMask745 : ℕ := 0x11000000041440000410040441000401 <<< 5659

private theorem registeredMask745_eq : primeRowTree 0 745 14 = registeredMask745 := by decide +kernel

private def registeredMask759 : ℕ := 0x50441411001040410401 <<< 5791

private theorem registeredMask759_eq : primeRowTree 0 759 14 = registeredMask759 := by decide +kernel

private def registeredMask773 : ℕ := 0x104040001100001040000004001001100001040005 <<< 5879

private theorem registeredMask773_eq : primeRowTree 0 773 15 = registeredMask773 := by decide +kernel

private def registeredMask788 : ℕ := 0x101005004040040140104100041 <<< 6047

private theorem registeredMask788_eq : primeRowTree 0 788 14 = registeredMask788 := by decide +kernel

private def registeredMask802 : ℕ := 0x1410401000040441011400000401 <<< 6163

private theorem registeredMask802_eq : primeRowTree 0 802 14 = registeredMask802 := by decide +kernel

private def registeredMask816 : ℕ := 0x41410041010410401400401 <<< 6277

private theorem registeredMask816_eq : primeRowTree 0 816 14 = registeredMask816 := by decide +kernel

private def registeredMask830 : ℕ := 0x1010000000401011000050000041000001010041 <<< 6373

private theorem registeredMask830_eq : primeRowTree 0 830 14 = registeredMask830 := by decide +kernel

private def registeredMask844 : ℕ := 0x10400040001001010000441410051 <<< 6547

private theorem registeredMask844_eq : primeRowTree 0 844 14 = registeredMask844 := by decide +kernel

private def registeredMask858 : ℕ := 0x400050000011000401050050041001 <<< 6661

private theorem registeredMask858_eq : primeRowTree 0 858 14 = registeredMask858 := by decide +kernel

private def registeredMask872 : ℕ := 0x40050410001011440000401401 <<< 6781

private theorem registeredMask872_eq : primeRowTree 0 872 14 = registeredMask872 := by decide +kernel

private def registeredMask886 : ℕ := 0x44101041105005000000041101 <<< 6899

private theorem registeredMask886_eq : primeRowTree 0 886 15 = registeredMask886 := by decide +kernel

private def registeredMask : ℕ := ((((((registeredMask0 ||| registeredMask14) ||| (registeredMask28 ||| registeredMask42)) ||| ((registeredMask56 ||| registeredMask70) ||| (registeredMask84 ||| registeredMask98))) ||| (((registeredMask112 ||| registeredMask126) ||| (registeredMask140 ||| registeredMask154)) ||| ((registeredMask168 ||| registeredMask182) ||| (registeredMask196 ||| registeredMask210)))) ||| ((((registeredMask225 ||| registeredMask239) ||| (registeredMask253 ||| registeredMask267)) ||| ((registeredMask281 ||| registeredMask295) ||| (registeredMask309 ||| registeredMask323))) ||| (((registeredMask337 ||| registeredMask351) ||| (registeredMask365 ||| registeredMask379)) ||| ((registeredMask393 ||| registeredMask407) ||| (registeredMask421 ||| registeredMask435))))) ||| (((((registeredMask450 ||| registeredMask464) ||| (registeredMask478 ||| registeredMask492)) ||| ((registeredMask506 ||| registeredMask520) ||| (registeredMask534 ||| registeredMask548))) ||| (((registeredMask562 ||| registeredMask576) ||| (registeredMask590 ||| registeredMask604)) ||| ((registeredMask618 ||| registeredMask632) ||| (registeredMask646 ||| registeredMask660)))) ||| ((((registeredMask675 ||| registeredMask689) ||| (registeredMask703 ||| registeredMask717)) ||| ((registeredMask731 ||| registeredMask745) ||| (registeredMask759 ||| registeredMask773))) ||| (((registeredMask788 ||| registeredMask802) ||| (registeredMask816 ||| registeredMask830)) ||| ((registeredMask844 ||| registeredMask858) ||| (registeredMask872 ||| registeredMask886))))))

private theorem registeredMask_eq : primeRowTree 6 0 901 = registeredMask :=
  (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask0_eq registeredMask14_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask28_eq registeredMask42_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask56_eq registeredMask70_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask84_eq registeredMask98_eq))) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask112_eq registeredMask126_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask140_eq registeredMask154_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask168_eq registeredMask182_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask196_eq registeredMask210_eq)))) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask225_eq registeredMask239_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask253_eq registeredMask267_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask281_eq registeredMask295_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask309_eq registeredMask323_eq))) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask337_eq registeredMask351_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask365_eq registeredMask379_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask393_eq registeredMask407_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask421_eq registeredMask435_eq))))) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask450_eq registeredMask464_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask478_eq registeredMask492_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask506_eq registeredMask520_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask534_eq registeredMask548_eq))) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask562_eq registeredMask576_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask590_eq registeredMask604_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask618_eq registeredMask632_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask646_eq registeredMask660_eq)))) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask675_eq registeredMask689_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask703_eq registeredMask717_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask731_eq registeredMask745_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask759_eq registeredMask773_eq))) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask788_eq registeredMask802_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask816_eq registeredMask830_eq)) (congrArg₂ (fun a b : ℕ => a ||| b) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask844_eq registeredMask858_eq) (congrArg₂ (fun a b : ℕ => a ||| b) registeredMask872_eq registeredMask886_eq))))))

private def sieveParams : List Row := [(2,12), (3,12), (5,11), (7,10), (11,10), (13,10), (17,9), (19,9), (23,9), (29,8), (31,8), (37,8), (41,8), (43,8), (47,8), (53,8), (59,7), (61,7), (67,7), (71,7), (73,7), (79,7), (83,7)]

private theorem parameters_valid : sieveParams.all
    (fun q => decide (2 ≤ q.1 ∧ 7001 < q.1*2^q.2)) = true := by decide +kernel

private theorem sieve_false {i : ℕ} (hp : i.Prime) (hcap : i ≤ 7001) :
    (mask sieveParams).testBit i = false := by
  cases h : (mask sieveParams).testBit i with
  | false => rfl
  | true =>
    obtain ⟨q, hq, hit⟩ := (mask_spec sieveParams i).mp h
    obtain ⟨hq2,hu⟩ := of_decide_eq_true (List.all_eq_true.mp parameters_valid q hq)
    obtain ⟨hl,hd⟩ := (crossed_spec (q := q) (n := i) (by omega) (by omega)).mp hit
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega

private theorem union_certificate :
    (registeredMask ||| mask sieveParams ||| (2^2-1)) % (2^7002) = 2^7002-1 := by decide +kernel

theorem bitmap_contains {p : ℕ} (hp : p.Prime) (hcap : p ≤ 7001) :
    ∃ j < 901, primeAt j = p := by
  have h := congrArg (fun t : ℕ => t.testBit p) union_certificate
  have hl := hp.two_le
  have top : p < 7002 := by omega
  have out : ¬ p < 2 := by omega
  have hm : registeredMask.testBit p = true := by
    simpa only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
      decide_eq_true top,decide_eq_false out,sieve_false hp hcap,Bool.or_false,Bool.true_and] using h
  rw [←registeredMask_eq] at hm
  obtain ⟨j,hj,hu,he⟩ := primeRowTree_hit 6 0 901 p hm
  exact ⟨j,by omega,he⟩

end W9061584.Search
