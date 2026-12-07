# Sidon sets at the critical density

The target is [Erdős 1191(i)](https://lefttosolve.com/p/Erdos1191.erdos_1191.parts.i). For every infinite Sidon set of natural numbers, the lower limit of the count through x times √(log(x)/x) is conjectured to vanish. The canonical Lean declaration is `Erdos1191.erdos_1191.parts.i`. The reduction using dyadic ranks is documented in the [W96 archive](https://github.com/tharunekam/math-work/blob/614b1fee57a0b1418ac42fece047264e48568634/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/finite/FINITE-ENVELOPES.md).

For each finite horizon H let d(H) be the minimum possible maximum of a[2^k]/((k+1)4^k) for 0 ≤ k ≤ H, over increasing natural Sidon rulers starting with index zero. The compactness argument in the archive reduces the root to showing that d(H) is unbounded. A bounded collection of finite computations alone leaves that issue open.

1. Reproduce the archived 2,049-mark ruler from its modular parameters. Explore changes to its exceptional marks while preserving exact validity and all earlier rank caps. Compare results by integer cross multiplication.
2. For a verified improvement, archive the explicit coordinates, all twelve rank comparisons and independent complete tests of unordered sums (including doubles) and positive differences.
3. Investigate one-cut compression or displacement. Identify exactly which equalities can first arise when a suffix is translated. A formal lemma should quantify over all candidate shifts and isolate the obstruction to improving or extending the finite ruler.
4. To settle the root, obtain an obstruction at some horizon for every coefficient, or a uniform construction for all horizons with one fixed coefficient. Reserve the upstream proof path for a complete solution accepted by the stock checker.

The earlier bounded-window singleton refutation is already reported in [upstream issue 111305](https://github.com/lefttosolve2/open-math-agents/issues/111305).


## Finite results for horizons eleven and twelve

The 2,049-mark ruler gives d(11) ≤ 149/128. Its largest ratio is attained at k=3 and its final coordinate is 58,552,851. All 2,100,225 unordered sums, including doubles, are distinct. Its newline-delimited SHA-256 is 5f9dc1165c267d37af171e953e72d6cfe121e5b4c31bbfbc9966f96600a850cd.

To reproduce it, start with W96's H11.params at 966cab395e8b774031aa92a85927578ced948f44 and append the exceptional marks 192909, 8034, 146661, 26140, in that order. Raise the search ceiling to 68,000,000. Stop the first pass as soon as the set has 2,049 marks. Try every lift of every residue again through the maximum of this first pass, in increasing coordinate order, allowing reuse of a residue whenever all unordered sums remain unique. Sort and take the first 2,049 marks. A separate replay reproduced every byte.

For this witness, shortening a single gap cannot improve the coefficient. At rank eight the mark is 298. There are 290 order-preserving positive shifts at the first eight cuts, and each gives two different unordered pairs with equal sums. Later cuts leave rank eight fixed.

The 4,097-mark ruler gives d(12) ≤ 2042241/1310720, attained at k=9. Its last coordinate is 326,354,153. All 8,390,656 positive differences and all 8,394,753 unordered sums are distinct. The coordinates have SHA-256 eb5dfa584fd0b5a08a2dec155c47d06d26efe3becfbd514c5b748d6eb7984952. The replay parameters have SHA-256 f95463fde43770b02e9ccf3834c20e54e9952942a5c79561bf4ba8bb3131ce74.

The all-horizons question remains open.


## Research source and finite replay

The one-cut lemma characterizes the shifts that preserve a ruler. A crossing difference changes by the shift; an internal difference stays fixed. A new collision therefore occurs precisely when the shift equals an old crossing difference minus an old internal difference.

The twelve helper declarations passed a compatibility run in Lean 4.36.0 with the sum-based Sidon predicate written explicitly. The compiler reported zero warnings and errors. The only dependencies reported by `#print axioms` were `propext`, `Classical.choice` and `Quot.sound`. The pinned research check must compile the source below with its actual import under Lean 4.33.1.

<details><summary>SidonWindows.lean (twelve research lemmas)</summary>

<!-- sidon-windows-lean -->
```lean
import Mathlib
import FormalConjecturesForMathlib.Combinatorics.Basic

namespace SidonWindows

variable {n : ℕ}

/-- A pair of indices straddles the chosen cut. -/
def Cross (t i j : Fin n) : Prop := i < t ∧ t ≤ j

instance (t i j : Fin n) : Decidable (Cross t i j) :=
  inferInstanceAs (Decidable (i < t ∧ t ≤ j))

/-- Translate the suffix after a cut, using integer subtraction. -/
def shorten (x : Fin n → ℤ) (t : Fin n) (s : ℤ) (i : Fin n) : ℤ :=
  if i < t then x i else x i - s

def UniqueDiff (x : Fin n → ℤ) : Prop :=
  ∀ i j u v : Fin n, i < j → u < v →
    x j - x i = x v - x u → i = u ∧ j = v

def crossPairs (t : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ Cross t p.1 p.2

def withinPairs (t : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ Cross t p.1 p.2

/-- Every entry is the sole shift at which a particular cross pair
and a particular internal pair have equal labels. -/
def forbidden (x : Fin n → ℤ) (t : Fin n) : Finset ℤ :=
  ((crossPairs t).product (withinPairs t)).image fun p =>
    (x p.1.2 - x p.1.1) - (x p.2.2 - x p.2.1)

theorem mem_forbidden_iff (x : Fin n → ℤ) (t : Fin n) (s : ℤ) :
    s ∈ forbidden x t ↔ ∃ i j u v : Fin n, i < j ∧ u < v ∧
      Cross t i j ∧ ¬ Cross t u v ∧ s = (x j - x i) - (x v - x u) := by
  constructor
  · intro h
    obtain ⟨⟨⟨i,j⟩,⟨u,v⟩⟩, hp, he⟩ := Finset.mem_image.mp h
    obtain ⟨hc, hw⟩ := Finset.mem_product.mp hp
    obtain ⟨hij, hcross⟩ := (Finset.mem_filter.mp hc).2
    obtain ⟨huv, hwithin⟩ := (Finset.mem_filter.mp hw).2
    exact ⟨i, j, u, v, hij, huv, hcross, hwithin, he.symm⟩
  · rintro ⟨i, j, u, v, hij, huv, hc, hw, he⟩
    apply Finset.mem_image.mpr
    refine ⟨((i,j),(u,v)), Finset.mem_product.mpr ⟨?_, ?_⟩, he.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hc⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hw⟩

theorem card_forbidden_le (x : Fin n → ℤ) (t : Fin n) :
    (forbidden x t).card ≤ (crossPairs t).card * (withinPairs t).card := by
  calc
    (forbidden x t).card ≤ ((crossPairs t).product (withinPairs t)).card :=
      Finset.card_image_le
    _ = _ := by simp

theorem shorten_difference (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    {i j : Fin n} (hij : i < j) :
    shorten x t s j - shorten x t s i =
      if Cross t i j then (x j - x i) - s else x j - x i := by
  unfold shorten Cross
  split_ifs <;> omega

/-- An exact finite test for the effect of shortening one gap. -/
theorem shorten_unique_iff (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    (hx : UniqueDiff x) :
    UniqueDiff (shorten x t s) ↔ s ∉ forbidden x t := by
  constructor
  · intro h hm
    obtain ⟨i, j, u, v, hij, huv, hc, hw, hs⟩ := (mem_forbidden_iff x t s).mp hm
    have he : shorten x t s j - shorten x t s i =
        shorten x t s v - shorten x t s u := by
      rw [shorten_difference x t s hij, shorten_difference x t s huv]
      simp [hc, hw]
      omega
    obtain ⟨ei, ej⟩ := h i j u v hij huv he
    subst u
    subst v
    exact hw hc
  · intro h i j u v hij huv he
    rw [shorten_difference x t s hij, shorten_difference x t s huv] at he
    by_cases hc : Cross t i j
    · by_cases hd : Cross t u v
      · simp [hc, hd] at he
        exact hx i j u v hij huv (by omega)
      · simp [hc, hd] at he
        exact (h ((mem_forbidden_iff x t s).mpr
          ⟨i, j, u, v, hij, huv, hc, hd, by omega⟩)).elim
    · by_cases hd : Cross t u v
      · simp [hc, hd] at he
        exact (h ((mem_forbidden_iff x t s).mpr
          ⟨u, v, i, j, huv, hij, hd, hc, by omega⟩)).elim
      · simp [hc, hd] at he
        exact hx i j u v hij huv he

theorem strictlyIncreasing_shorten (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    (hm : StrictMono x) (hgap : ∀ i j, Cross t i j → s < x j - x i) :
    StrictMono (shorten x t s) := by
  intro i j hij
  have hh : 0 < shorten x t s j - shorten x t s i := by
    rw [shorten_difference x t s hij]
    split_ifs with hc
    · have := hgap i j hc
      omega
    · have := hm hij
      omega
  omega

/-- Every nonnegative shortening preserves each original upper rank bound. -/
theorem shorten_le (x : Fin n → ℤ) (t : Fin n) {s : ℤ} (hs : 0 ≤ s)
    (i : Fin n) : shorten x t s i ≤ x i := by
  unfold shorten
  split <;> omega

theorem rank_caps (x cap : Fin n → ℤ) (t : Fin n) {s : ℤ} (hs : 0 ≤ s)
    (hc : ∀ i, x i ≤ cap i) (i : Fin n) : shorten x t s i ≤ cap i :=
  (shorten_le x t hs i).trans (hc i)

/-- Relates the ordered-difference criterion to the stock, sum-based predicate. -/
theorem range_isSidon_iff_unique (x : Fin n → ℤ) (hm : StrictMono x) :
    IsSidon (Set.range x) ↔ UniqueDiff x := by
  constructor
  · intro h i j u v hij huv he
    have hh : x j + x u = x v + x i := by omega
    rcases h (x j) ⟨j, rfl⟩ (x v) ⟨v, rfl⟩ (x u) ⟨u, rfl⟩ (x i) ⟨i, rfl⟩ hh
      with hpair | hpair
    · exact ⟨hm.injective hpair.2.symm, hm.injective hpair.1⟩
    · exact ((ne_of_gt (hm hij)) hpair.1).elim
  · intro h a ha b hb c hc d hd he
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    obtain ⟨k, rfl⟩ := hc
    obtain ⟨l, rfl⟩ := hd
    rcases lt_trichotomy i j with hij | hij | hji
    · have hstr := hm hij
      have hlk : l < k := by
        by_contra! hkl
        have := hm.monotone hkl
        omega
      obtain ⟨hil, hjk⟩ := h i j l k hij hlk (by omega)
      exact Or.inr ⟨congrArg x hil, congrArg x hjk.symm⟩
    · subst j
      exact Or.inl ⟨rfl, by omega⟩
    · have hstr := hm hji
      have hkl : k < l := by
        by_contra! hlk
        have := hm.monotone hlk
        omega
      obtain ⟨hjk, hil⟩ := h j i k l hji hkl (by omega)
      exact Or.inr ⟨congrArg x hil, congrArg x hjk.symm⟩

theorem shorten_isSidon_iff (x : Fin n → ℤ) (t : Fin n) (s : ℤ)
    (hm : StrictMono x) (hs : IsSidon (Set.range x))
    (hgap : ∀ i j, Cross t i j → s < x j - x i) :
    IsSidon (Set.range (shorten x t s)) ↔ s ∉ forbidden x t := by
  rw [range_isSidon_iff_unique _ (strictlyIncreasing_shorten x t s hm hgap)]
  exact shorten_unique_iff x t s ((range_isSidon_iff_unique x hm).mp hs)

theorem exists_safe_shift (x : Fin n → ℤ) (t : Fin n) (choices : Finset ℤ)
    (hsize : (crossPairs t).card * (withinPairs t).card < choices.card) :
    ∃ s ∈ choices, s ∉ forbidden x t := by
  by_contra! h
  have hsub : choices ⊆ forbidden x t := fun s hs => h s hs
  exact (not_le_of_gt hsize) ((Finset.card_le_card hsub).trans (card_forbidden_le x t))

/-- For consecutive indices, the smallest crossing difference is the gap itself. -/
theorem below_cross_of_below_gap (x : Fin n → ℤ) (lo t : Fin n)
    (hadj : lo.val + 1 = t.val) (hm : StrictMono x) {s : ℤ}
    (hs : s < x t - x lo) (i j : Fin n) (hc : Cross t i j) :
    s < x j - x i := by
  have hi : i ≤ lo := by
    have hi' : i.val < t.val := hc.1
    change i.val ≤ lo.val
    omega
  have hleft := hm.monotone hi
  have hright := hm.monotone hc.2
  omega

/-- More candidate shifts than potential collisions guarantee a strictly
shorter suffix satisfying the same rank bounds and the stock Sidon predicate. -/
theorem exists_feasible_shortening (x cap : Fin n → ℤ) (lo t : Fin n)
    (hadj : lo.val + 1 = t.val) (hm : StrictMono x) (hsid : IsSidon (Set.range x))
    (hcap : ∀ i, x i ≤ cap i) (choices : Finset ℤ)
    (hsize : (crossPairs t).card * (withinPairs t).card < choices.card)
    (hb : ∀ s ∈ choices, 0 < s ∧ s < x t - x lo) :
    ∃ s ∈ choices, 0 < s ∧ StrictMono (shorten x t s) ∧
      IsSidon (Set.range (shorten x t s)) ∧ ∀ i, shorten x t s i ≤ cap i := by
  obtain ⟨s, hs, hn⟩ := exists_safe_shift x t choices hsize
  obtain ⟨hspos, hsmall⟩ := hb s hs
  have hg := below_cross_of_below_gap x lo t hadj hm hsmall
  exact ⟨s, hs, hspos, strictlyIncreasing_shorten x t s hm hg,
    (shorten_isSidon_iff x t s hm hsid hg).mpr hn,
    rank_caps x cap t hspos.le hcap⟩

end SidonWindows
```

</details>

<details><summary>Reproduction parameters for the 4,097-mark ruler</summary>

Save the following two lines as `h12.params`, with a final newline. Compile W96's unmodified [replay.cpp](https://github.com/tharunekam/math-work/blob/614b1fee57a0b1418ac42fece047264e48568634/research/lefttosolve/Erdos1191.erdos_1191.parts.i/w96/gen4/finite/replay.cpp) and run `./replay h12.params > h12.txt`. The hashes appear above.

<!-- sidon-h12-params -->
```text
12 4139 2 8394359 7125318 348966092
0 1 3 7 12 20 30 44 65 80 96 122 147 181 203 251 289 360 400 474 2055 2186 2298 2422 2799 2917 3429 3523 3689 3887 9868 10004 10258 10452 10718 10824 11059 11647 12139 12451 13715 13983 14647 15242 16127 16345 17112 46482 46824 47076 47645 47875 47973 49717 51491 53314 54361 54493 56684 57088 61830 62357 66227 66387 954057 4120371 3846824 3701266 4016567 3096172 2583291 3918475 4204577 4166442 4098793 3897210 4039499 3493000 4115970 3489673 4039400 2547825 3924300 2588814 696 3240 5219 11274 11976 12973 15181 17326 24030 24881 25333 29280 35013 39605 42265 43296 44613 45055 33570 49951 52440 52680 53977 55759 58108 71271 72681 73408 76782 81398 82186 83174 84834 93945 96063 97848 98429 99604 101433 104043 112889 113680 115377 117340 117861 121082 124944 126534 129594 131344 134556 141122 143034 143617 147753 149711 157144 163181 163866 167119 168674 170277 191531 199690 201012 202735 218548 219031 225389 225711 229448 238298 245064 249286 251813 257943 270065 270468 271373 278282 284555 289446 294677 296670 297106 305209 305999 308080 309303 309843 316218 325239 325782 337974 342510 343074 352085 355402 374388 376578 379523 382700 390633 394569 405768 408099 409037 412060 412695 415047 426785 430962 431616 434728 442503 445516 454493 463387 474896 480993 486900 491138 493507 499709 512324 514151 518352 520040 521569 524094 531000 532636 537702 556922 560961 582296 587691 593481 598488 601913 605569 623850 631763 632298 641072 642144 650791 655979 664699 669728 670123 672620 687380 688700 706070 707356 710255 720545 720688 721031 723262 725602 726541 728682 729026 731958 733607 734112 738098 744500 751675 769513 772089 792485 792710 794991 802290 816399 825351 835167 847601 855280 864348 872693 875968 876828 881160 886822 887737 899043 899218 905366 911405 916979 917649 921474 938262 948896 977119 982804 984668 1028895 1045219 1061899 1062295 1080824 1093015 1102274 1147642 1165400 1166960 1182320 1191833 1205013 1228346 1233076 1234744 1238938 1260199 1264643 1271530 1283422 1310949 1326511 1326631 1362955 1386717 1393569 1394578 1402687 1417033 1419030 1425656 1441724 1442763 1443387 1472349 1491033 1504893 1513834 1525517 1547922 1560900 1572997 1577532 1578255 1603190 1630830 1635034 1641143 1643966 1658374 1670406 1672573 1694901 1698529 1714527 1715363 1763075 1763574 1765839 1772345 1792681 1796161 1801114 1819255 1824874 1827692 1837741 1847653 1855654 1866200 1877475 1891220 1892107 1893972 1899765 1914944 1928561 1935122 1936851 1967739 1999337 2002266 2005066 2015156 2021078 2035326 2042665 2052726 2053947 2132639 2136426 2158366 2172693 2179283 2189488 2214350 2254557 2269215 2281467 2285869 2305248 2313152 2333565 2336024 2352234 2355512 2356538 2370707 2408131 2425529 2432059 2441459 2451239 2470412 2471573 2481714 2482890 2492193 2507105 2533270 2571360 2596564 2625108 2632531 2642707 2645252 2657591 2666895 2670729 2671225 2688856 2707719 2733492 2741922 2742375 2749454 2763321 2764247 2768313 2773378 2812880 2817441 2832750 2859578 2878143 2881213 2899074 2904194 2910480 2920207 2930858 2937367 2966652 2976415 2984759 3005464 3007141 3008661 3012661 3015565 3021863 3047996 3049513 3084358 3098624 3103444 3104445 3122156 3136578 3188204 3195139 3212604 3223422 3255124 3262766 3299216 3338658 3356517 3375434 3376768 3397562 3403938 3417946 3418412 3422858 3423636 3455041 3472675 3475105 3490332 3513955 3514304 3536967 3545334 3547730 3562055 3577670 3579611 3582255 3590816 3624886 3648075 3652597 3656438 3670407 3686132 3706290 3742954 3748148 3752044 3770849 3792947 3820441 3837610 3852362 3855386 3878197 3887590 3907331 3937873 3938678 3944907 3945148 3981929 4008565 4013678 4020337 4047512 4057493 4068554 4084482 3646196 4120074 4132291 4155430 4188014 4190304 4195677 4263942 4275327 4280721 4311427 4322670 4352960 4371989 4385648 4431557 4464768 4471421 4564774 4594062 4595953 4618951 4633927 4660970 4678665 4726345 4798430 4819356 4877861 4905141 4973637 4992125 4998495 5003258 5011386 5018335 5085828 5089055 5110135 5145604 5181298 5240721 5271217 5299380 5300782 5320550 5364445 5381004 5393622 5411273 5457111 5468234 5476164 5482647 5497506 5498120 5500076 5524883 5537736 5543903 5592733 5706551 5740200 5750050 5781629 5791585 5798508 5868051 5880554 5897075 5906907 5922571 5942425 5977708 6012461 6025120 6033349 6051267 6092734 6123279 6220322 6220628 6233379 6234413 6241523 6302571 6318063 6340839 6348244 6355345 6366137 6371591 6382151 6428808 6445869 6460000 6477320 6488067 6491774 6492342 6538290 6540158 6572506 6667497 6677666 6684825 6714677 6722991 6762109 6763099 6764681 6844877 6870381 6878163 6919048 6928387 6965534 7014402 7028945 7040128 7113845 7115782 7136606 7137777 7246223 7273285 7306473 7354515 7407449 7413386 7496292 7532489 7547007 7629379 7630850 7651420 7732439 7744050 7751553 7764692 7769315 7773164 7801751 7802866 7847129 7870171 7871629 7886963 7896335 7905150 8003761 8011621 8021913 8043675 8045557 8093622 8114062 8218683 8219741 8223145 8224387 8277818 8278810 8306524 8334047 8354407 8355909 8381492 8395529 8396998 8399414 8452375 8535409 8572202 8589597 8590366 8596715 8609916 8610486 8612502 8654830 8695911 8731539 8732547 8760294 8835391 8856755 8899193 8909471 8912641 8926598 8976952 8985544 8988169 9006452 9018624 9033332 9046450 9124594 9148837 9220104 9233959 9265835 9266561 9286417 9360855 9365054 9369313 9401811 9410467 9446145 9459475 9520302 9540917 9544582 9559436 9608978 9615111 9645778 9647420 9667403 9671914 9824399 9835152 9855970 9908832 9947276 9957578 9988857 10004458 10047149 10063189 10075275 10103815 10113830 10123527 10134236 10141378 10156730 10184374 10195341 10291984 10334437 10335726 10342241 10370722 10409562 10421797 10423464 10505481 10528335 10535326 10603103 10604228 10690702 10692385 10697251 10730547 10744901 10750135 10763601 10766131 10791243 10819140 10825816 10855404 10866718 10907877 10958612 10982023 10988714 10992856 11024490 11071121 11083287 11087942 11099525 11119135 11125305 11152084 11155303 11165229 11169252 11207192 11247850 11262629 11346386 11510371 11510762 11557737 11561241 11577687 11585232 11626279 11660355 11743160 11807671 11810478 11822435 11850888 11856478 11898593 11910800 11972286 12014373 12023634 12056425 12079237 12110352 12130233 12137328 12142086 12226151 12240612 12242186 12309573 12312861 12319265 12333563 12431253 12432221 12553603 12557558 12589359 12606524 12658585 12699045 12699770 12713324 12727312 12728637 12737311 12744022 12789720 12818925 12889022 12898141 12907270 12950935 12962790 12995384 13011296 13014801 13057230 13071501 13082418 13086381 13153885 13164347 13175955 13229067 13254642 13284284 13286761 13314721 13326000 13348757 13354808 13414900 13426351 13510903 13541799 13551084 13565588 13580589 13623892 13634441 13725845 13732401 13788872 13882302 13931398 13932454 13936915 13966663 13986006 14000171 14016357 14038994 14052550 14116306 14119574 14128538 14203527 14214137 14222057 14256131 14304504 14309237 14326587 14333845 14335064 14367685 14487865 14532633 14545667 14565061 14613137 14623842 14680199 14680410 14732822 14756644 14768134 14784615 14814825 14873511 14877359 14880762 14887424 14902127 14946372 15008875 15009629 15086185 15117903 15126197 15127121 15179082 15292420 15326374 15334930 15338301 15413179 15451234 15481059 15561696 15574776 15633455 15636791 15656491 15668603 15690457 15706972 15733583 15733916 15789418 15859084 15887432 15907347 15931064 15931177 15946821 15960467 16140386 16145064 16152455 16155871 16188177 16193377 16196116 16201504 16287830 16296549 16301075 16317571 16332736 16414777 16421422 16433781 16448933 16458000 16480570 16493657 16549533 16569463 16617944 16645808 16670036 16735433 16777369 16795219 16805227 16829542 16875126 16929555 16930782 16938312 16943484 16969182 16972483 17008868 17061349 17094736 17098517 17105459 17105873 17127182 17185757 17233333 17254393 17266538 17419474 17593939 17650347 17651094 17694684 17739059 17791962 17861311 17863374 15217473 17380940 17583166 17617748 17743956 17785904 17950075 17968190
```

</details>
