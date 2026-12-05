import XorChunk0
import XorChunk1
import XorChunk2
import XorChunk3
import XorChunk4

namespace EricksonXorArithmetic

private theorem finite_witness {k : Nat} (bound : k<904) (outside : k∉bad) : Realizable k := by
  by_cases k0 : k<24
  · have size : k-0<bp0.words.size := by change k-0<24; omega
    have at_k : bp0.start+(k-0)=k := by change 0+(k-0)=k; omega
    simpa only [at_k] using (block_witness bp0 size (by simpa only [at_k] using outside))
  by_cases k1 : k<48
  · have size : k-24<bp1.words.size := by change k-24<24; omega
    have at_k : bp1.start+(k-24)=k := by change 24+(k-24)=k; omega
    simpa only [at_k] using (block_witness bp1 size (by simpa only [at_k] using outside))
  by_cases k2 : k<72
  · have size : k-48<bp2.words.size := by change k-48<24; omega
    have at_k : bp2.start+(k-48)=k := by change 48+(k-48)=k; omega
    simpa only [at_k] using (block_witness bp2 size (by simpa only [at_k] using outside))
  by_cases k3 : k<96
  · have size : k-72<bp3.words.size := by change k-72<24; omega
    have at_k : bp3.start+(k-72)=k := by change 72+(k-72)=k; omega
    simpa only [at_k] using (block_witness bp3 size (by simpa only [at_k] using outside))
  by_cases k4 : k<120
  · have size : k-96<bp4.words.size := by change k-96<24; omega
    have at_k : bp4.start+(k-96)=k := by change 96+(k-96)=k; omega
    simpa only [at_k] using (block_witness bp4 size (by simpa only [at_k] using outside))
  by_cases k5 : k<144
  · have size : k-120<bp5.words.size := by change k-120<24; omega
    have at_k : bp5.start+(k-120)=k := by change 120+(k-120)=k; omega
    simpa only [at_k] using (block_witness bp5 size (by simpa only [at_k] using outside))
  by_cases k6 : k<168
  · have size : k-144<bp6.words.size := by change k-144<24; omega
    have at_k : bp6.start+(k-144)=k := by change 144+(k-144)=k; omega
    simpa only [at_k] using (block_witness bp6 size (by simpa only [at_k] using outside))
  by_cases k7 : k<192
  · have size : k-168<bp7.words.size := by change k-168<24; omega
    have at_k : bp7.start+(k-168)=k := by change 168+(k-168)=k; omega
    simpa only [at_k] using (block_witness bp7 size (by simpa only [at_k] using outside))
  by_cases k8 : k<216
  · have size : k-192<bp8.words.size := by change k-192<24; omega
    have at_k : bp8.start+(k-192)=k := by change 192+(k-192)=k; omega
    simpa only [at_k] using (block_witness bp8 size (by simpa only [at_k] using outside))
  by_cases k9 : k<240
  · have size : k-216<bp9.words.size := by change k-216<24; omega
    have at_k : bp9.start+(k-216)=k := by change 216+(k-216)=k; omega
    simpa only [at_k] using (block_witness bp9 size (by simpa only [at_k] using outside))
  by_cases k10 : k<264
  · have size : k-240<bp10.words.size := by change k-240<24; omega
    have at_k : bp10.start+(k-240)=k := by change 240+(k-240)=k; omega
    simpa only [at_k] using (block_witness bp10 size (by simpa only [at_k] using outside))
  by_cases k11 : k<288
  · have size : k-264<bp11.words.size := by change k-264<24; omega
    have at_k : bp11.start+(k-264)=k := by change 264+(k-264)=k; omega
    simpa only [at_k] using (block_witness bp11 size (by simpa only [at_k] using outside))
  by_cases k12 : k<312
  · have size : k-288<bp12.words.size := by change k-288<24; omega
    have at_k : bp12.start+(k-288)=k := by change 288+(k-288)=k; omega
    simpa only [at_k] using (block_witness bp12 size (by simpa only [at_k] using outside))
  by_cases k13 : k<336
  · have size : k-312<bp13.words.size := by change k-312<24; omega
    have at_k : bp13.start+(k-312)=k := by change 312+(k-312)=k; omega
    simpa only [at_k] using (block_witness bp13 size (by simpa only [at_k] using outside))
  by_cases k14 : k<360
  · have size : k-336<bp14.words.size := by change k-336<24; omega
    have at_k : bp14.start+(k-336)=k := by change 336+(k-336)=k; omega
    simpa only [at_k] using (block_witness bp14 size (by simpa only [at_k] using outside))
  by_cases k15 : k<384
  · have size : k-360<bp15.words.size := by change k-360<24; omega
    have at_k : bp15.start+(k-360)=k := by change 360+(k-360)=k; omega
    simpa only [at_k] using (block_witness bp15 size (by simpa only [at_k] using outside))
  by_cases k16 : k<408
  · have size : k-384<bp16.words.size := by change k-384<24; omega
    have at_k : bp16.start+(k-384)=k := by change 384+(k-384)=k; omega
    simpa only [at_k] using (block_witness bp16 size (by simpa only [at_k] using outside))
  by_cases k17 : k<432
  · have size : k-408<bp17.words.size := by change k-408<24; omega
    have at_k : bp17.start+(k-408)=k := by change 408+(k-408)=k; omega
    simpa only [at_k] using (block_witness bp17 size (by simpa only [at_k] using outside))
  by_cases k18 : k<456
  · have size : k-432<bp18.words.size := by change k-432<24; omega
    have at_k : bp18.start+(k-432)=k := by change 432+(k-432)=k; omega
    simpa only [at_k] using (block_witness bp18 size (by simpa only [at_k] using outside))
  by_cases k19 : k<480
  · have size : k-456<bp19.words.size := by change k-456<24; omega
    have at_k : bp19.start+(k-456)=k := by change 456+(k-456)=k; omega
    simpa only [at_k] using (block_witness bp19 size (by simpa only [at_k] using outside))
  by_cases k20 : k<504
  · have size : k-480<bp20.words.size := by change k-480<24; omega
    have at_k : bp20.start+(k-480)=k := by change 480+(k-480)=k; omega
    simpa only [at_k] using (block_witness bp20 size (by simpa only [at_k] using outside))
  by_cases k21 : k<528
  · have size : k-504<bp21.words.size := by change k-504<24; omega
    have at_k : bp21.start+(k-504)=k := by change 504+(k-504)=k; omega
    simpa only [at_k] using (block_witness bp21 size (by simpa only [at_k] using outside))
  by_cases k22 : k<552
  · have size : k-528<bp22.words.size := by change k-528<24; omega
    have at_k : bp22.start+(k-528)=k := by change 528+(k-528)=k; omega
    simpa only [at_k] using (block_witness bp22 size (by simpa only [at_k] using outside))
  by_cases k23 : k<576
  · have size : k-552<bp23.words.size := by change k-552<24; omega
    have at_k : bp23.start+(k-552)=k := by change 552+(k-552)=k; omega
    simpa only [at_k] using (block_witness bp23 size (by simpa only [at_k] using outside))
  by_cases k24 : k<600
  · have size : k-576<bp24.words.size := by change k-576<24; omega
    have at_k : bp24.start+(k-576)=k := by change 576+(k-576)=k; omega
    simpa only [at_k] using (block_witness bp24 size (by simpa only [at_k] using outside))
  by_cases k25 : k<624
  · have size : k-600<bp25.words.size := by change k-600<24; omega
    have at_k : bp25.start+(k-600)=k := by change 600+(k-600)=k; omega
    simpa only [at_k] using (block_witness bp25 size (by simpa only [at_k] using outside))
  by_cases k26 : k<648
  · have size : k-624<bp26.words.size := by change k-624<24; omega
    have at_k : bp26.start+(k-624)=k := by change 624+(k-624)=k; omega
    simpa only [at_k] using (block_witness bp26 size (by simpa only [at_k] using outside))
  by_cases k27 : k<672
  · have size : k-648<bp27.words.size := by change k-648<24; omega
    have at_k : bp27.start+(k-648)=k := by change 648+(k-648)=k; omega
    simpa only [at_k] using (block_witness bp27 size (by simpa only [at_k] using outside))
  by_cases k28 : k<696
  · have size : k-672<bp28.words.size := by change k-672<24; omega
    have at_k : bp28.start+(k-672)=k := by change 672+(k-672)=k; omega
    simpa only [at_k] using (block_witness bp28 size (by simpa only [at_k] using outside))
  by_cases k29 : k<720
  · have size : k-696<bp29.words.size := by change k-696<24; omega
    have at_k : bp29.start+(k-696)=k := by change 696+(k-696)=k; omega
    simpa only [at_k] using (block_witness bp29 size (by simpa only [at_k] using outside))
  by_cases k30 : k<744
  · have size : k-720<bp30.words.size := by change k-720<24; omega
    have at_k : bp30.start+(k-720)=k := by change 720+(k-720)=k; omega
    simpa only [at_k] using (block_witness bp30 size (by simpa only [at_k] using outside))
  by_cases k31 : k<768
  · have size : k-744<bp31.words.size := by change k-744<24; omega
    have at_k : bp31.start+(k-744)=k := by change 744+(k-744)=k; omega
    simpa only [at_k] using (block_witness bp31 size (by simpa only [at_k] using outside))
  by_cases k32 : k<792
  · have size : k-768<bp32.words.size := by change k-768<24; omega
    have at_k : bp32.start+(k-768)=k := by change 768+(k-768)=k; omega
    simpa only [at_k] using (block_witness bp32 size (by simpa only [at_k] using outside))
  by_cases k33 : k<816
  · have size : k-792<bp33.words.size := by change k-792<24; omega
    have at_k : bp33.start+(k-792)=k := by change 792+(k-792)=k; omega
    simpa only [at_k] using (block_witness bp33 size (by simpa only [at_k] using outside))
  by_cases k34 : k<840
  · have size : k-816<bp34.words.size := by change k-816<24; omega
    have at_k : bp34.start+(k-816)=k := by change 816+(k-816)=k; omega
    simpa only [at_k] using (block_witness bp34 size (by simpa only [at_k] using outside))
  by_cases k35 : k<864
  · have size : k-840<bp35.words.size := by change k-840<24; omega
    have at_k : bp35.start+(k-840)=k := by change 840+(k-840)=k; omega
    simpa only [at_k] using (block_witness bp35 size (by simpa only [at_k] using outside))
  by_cases k36 : k<888
  · have size : k-864<bp36.words.size := by change k-864<24; omega
    have at_k : bp36.start+(k-864)=k := by change 864+(k-864)=k; omega
    simpa only [at_k] using (block_witness bp36 size (by simpa only [at_k] using outside))
  have size : k-888<bp37.words.size := by change k-888<16; omega
  have at_k : bp37.start+(k-888)=k := by change 888+(k-888)=k; omega
  simpa only [at_k] using (block_witness bp37 size (by simpa only [at_k] using outside))

private theorem neg_checked {n : Nat} (h : n<25) : ineligible n = true := by
  by_cases e0 : n=0
  · simpa only [e0] using xneg0
  by_cases e1 : n=1
  · simpa only [e1] using xneg1
  by_cases e2 : n=2
  · simpa only [e2] using xneg2
  by_cases e3 : n=3
  · simpa only [e3] using xneg3
  by_cases e4 : n=4
  · simpa only [e4] using xneg4
  by_cases e5 : n=5
  · simpa only [e5] using xneg5
  by_cases e6 : n=6
  · simpa only [e6] using xneg6
  by_cases e7 : n=7
  · simpa only [e7] using xneg7
  by_cases e8 : n=8
  · simpa only [e8] using xneg8
  by_cases e9 : n=9
  · simpa only [e9] using xneg9
  by_cases e10 : n=10
  · simpa only [e10] using xneg10
  by_cases e11 : n=11
  · simpa only [e11] using xneg11
  by_cases e12 : n=12
  · simpa only [e12] using xneg12
  by_cases e13 : n=13
  · simpa only [e13] using xneg13
  by_cases e14 : n=14
  · simpa only [e14] using xneg14
  by_cases e15 : n=15
  · simpa only [e15] using xneg15
  by_cases e16 : n=16
  · simpa only [e16] using xneg16
  by_cases e17 : n=17
  · simpa only [e17] using xneg17
  by_cases e18 : n=18
  · simpa only [e18] using xneg18
  by_cases e19 : n=19
  · simpa only [e19] using xneg19
  by_cases e20 : n=20
  · simpa only [e20] using xneg20
  by_cases e21 : n=21
  · simpa only [e21] using xneg21
  by_cases e22 : n=22
  · simpa only [e22] using xneg22
  by_cases e23 : n=23
  · simpa only [e23] using xneg23
  have eq : n=24 := by omega
  simpa only [eq] using xneg24

theorem not_bad {k : Nat} (ok : Realizable k) : k ∉ bad := by
  intro hb
  have hi : k≤205 := of_decide_eq_true (List.all_eq_true.mp
    (show (bad.all fun i => decide (i≤205)) = true by decide +kernel) k hb)
  obtain ⟨n,a,b,e,d,cap,total⟩ := ok
  have order : n<25 := by
    by_cases small : n<25
    · exact small
    · have scaled := Nat.mul_le_mul_left n (show 24 ≤ n-1 by omega)
      rw [Nat.mul_comm n 24] at scaled
      omega
  have h := neg_checked order
  have ha := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  have hbb := List.all_eq_true.mp ha b (List.mem_range.mpr (by omega))
  have he := List.all_eq_true.mp hbb e (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp he d (List.mem_range.mpr (by omega))
  have num : n*(n-1)/2-(3*a+8*b+14*e+21*d)=k := by omega
  simp [cap,num,hb] at hd

theorem classification (k : Nat) : Realizable k ↔ k ∉ bad := by
  constructor
  · exact not_bad
  · intro outside
    by_cases high : 904 ≤ k
    · exact three_into_four (large_three k high)
    · exact finite_witness (by omega) outside

theorem from_206 (k : Nat) (hi : 206 ≤ k) : Realizable k := by
  apply (classification k).mpr
  intro member
  have bound := of_decide_eq_true (List.all_eq_true.mp
    (show (bad.all fun i => decide (i≤205)) = true by decide +kernel) k member)
  omega

theorem sharp_205 : ¬Realizable 205 := fun w => not_bad w (by decide +kernel)

private def table3 : Array Nat := #[298,1130,67947,234,1066,5355,170,66987,5291,106,4395,5227,42,4331,5163,3435,4267,67627,
  3371,4203,2475,3307,4139,2411,3243,66603,2347,3179,1451,2283,3115,1387,2219,65579,1323,2155,
  427,1259,2091,363,1195,7212,299,1131,69676,235,1067,132140,171,6188,4460,107,68652,4396,
  43]

private def good3 (i : Nat) : Bool :=
  decide (valid (849+i) table3[i]! ∧ table3[i]!/8192%8=0)

private theorem small_three (i : Nat) (low : i<55) : Realizable3 (849+i) := by
  have ok := of_decide_eq_true (List.all_eq_true.mp
    (show (List.range 55).all good3 = true by decide +kernel) i (List.mem_range.mpr low))
  let code := table3[i]!
  have pair : valid (849+i) code ∧ code/8192%8=0 := ok
  obtain ⟨packed,zero⟩ := pair
  unfold valid at packed
  dsimp only at packed
  rw [zero] at packed
  refine ⟨code%64,code/64%16,code/1024%8,code/65536,?_,?_⟩ <;> omega

theorem from_849 (k : Nat) (bound : 849 ≤ k) : Realizable3 k := by
  by_cases big : 904 ≤ k
  · exact large_three k big
  · have num : 849+(k-849)=k := by omega
    rw [← num]
    exact small_three (k-849) (by omega)

private def excludes848 (n : Nat) : Bool :=
  (List.range 12).all fun a => (List.range 8).all fun b => (List.range 6).all fun d =>
    decide (4*a+6*b+8*d ≤ n → 848+3*a+8*b+21*d ≠ n*(n-1)/2)

private theorem below848 : ([42,43,44].all excludes848) = true := by decide +kernel

theorem sharp_848 : ¬Realizable3 848 := by
  intro w
  obtain ⟨n,a,b,d,cap,total⟩ := w
  have bot : 42 ≤ n := by
    by_cases big : 42 ≤ n
    · exact big
    · have top := Nat.mul_le_mul (show n≤41 by omega) (show n-1≤40 by omega)
      change n*(n-1)≤1640 at top
      omega
  have top : n≤44 := by
    by_cases small : n≤44
    · exact small
    · have scaled := Nat.mul_le_mul_left n (show 44 ≤ n-1 by omega)
      rw [Nat.mul_comm n 44] at scaled
      omega
  have mem : n ∈ [42,43,44] := by simp; omega
  have h := List.all_eq_true.mp below848 n mem
  have ha := List.all_eq_true.mp h a (List.mem_range.mpr (by omega))
  have hb := List.all_eq_true.mp ha b (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp hb d (List.mem_range.mpr (by omega))
  exact of_decide_eq_true hd cap total

theorem shifted_iff (m : Nat) : m ∈ forbidden ↔ ∃ j ∈ bad, m=j+1 ∨ m=j+2 := by
  constructor
  · intro h
    have checked : (forbidden.all fun v => bad.any fun j => decide (v=j+1 ∨ v=j+2)) = true := by decide +kernel
    obtain ⟨j,hj,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked m h)
    exact ⟨j,hj,of_decide_eq_true ok⟩
  · intro w
    obtain ⟨j,hj,eq⟩ := w
    have checked : (bad.all fun z => decide (z+1 ∈ forbidden ∧ z+2 ∈ forbidden)) = true := by decide +kernel
    obtain ⟨h1,h2⟩ := of_decide_eq_true (List.all_eq_true.mp checked j hj)
    rcases eq with rfl | rfl
    · exact h1
    · exact h2


theorem counts : bad.length=41 ∧ forbidden.length=77 := by decide +kernel

end EricksonXorArithmetic
