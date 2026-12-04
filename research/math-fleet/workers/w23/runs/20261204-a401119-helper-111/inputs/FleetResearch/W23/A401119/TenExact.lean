import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TenField
import FleetResearch.W23.A401119.TenFamilies
import FleetResearch.W23.A401119.TenPacked
import Mathlib

namespace MathFleet.W23.A401119

section

open OMA.S_oeis_a401119

def tenGoodBit (d : ℕ) : Bool := (0x68808040904020108200200148001200940800000804100321900000020800008220008040100000008000300244000b09028240041004000008008100004144800848040001804060000241140000000000840000040a01100824200001009a0082010880096000002002014020010400100180000180120410010424122420:ℕ).testBit d

end

section

open OMA.S_oeis_a401119

def tenGoodResidues : Finset ℕ := (Finset.Icc 1 1022).filter (fun d => tenGoodBit d)

end

section

open OMA.S_oeis_a401119

def tenClassIndex (u : Fin 1023) : Fin 32 :=
  ⟨(packedTableRead 9 0x980c00133f40135230023a00004482a00333f000919e800007a0029664001a9b00000430023863004f962000eb1400940000134930006d8a000922400002a80119010033c0000531f000db9e001068e004a03c006880000921e801ca5e003fd6800003e800985d00166a30040c760072a5c00791900152fb004cc00003ac3800e45600242f400001de00003a800e863001384500195f6000e320009a518015c00001a010001f46400cf788000000002dd64002ea78013782800fc10000e43e006a38800910000234e00037170006d4bc00006980186c10004646002dc780064828016e6000275320029000011d648023678000002600002a800ab4a8025d19002c208006645c012d00802289000448000087c38010c000021509000021000732f400d25e000ca2c003f90a008d924008f1e001d000002fd74006195c00f36700000aa0009510001436400772f00272a200271de0088b78005d00000006a001c1ae006933800003e8017c09001fc2e0092a64005c4f000608e000fcb2001f80000767a00204c4000d96200004d0005b9d002008d00009f8006c41000ab7d0001ef8001d8000079bc400ed71801c2e0000006200018d000a13d8027c380026d0800928e800006b8010000000017a005cb3400a93900000930010a7a0074cf000649d801308d0046000001981000750000194d5003ad96005ace800000700272740013da000924e0008c760026f2a002d81a001080001359a00160a2004ce6400004c40130978025c0b004b658000048c012b95002532200484000094480012703001bb1500001e4006e1c4005a4280098000010e3c00529d000739d800d200003855e002e2ec006e840000072000f9be006d1e0008371800ee590036e26007731000d40000194c8000948a00541e8000024001f2af000012e003f45c01300c80184710030178008780000a198801fc4400100fa00003f4005800001148b003e520007bc34007079001dcec003a400004eac8000c6f000526f000013e001bb4c008a02801725700208f8005f0f4004a280015c00004a4be003c8f0006e0f8000056002902c008a0ec006d91001c88b00360ac0068b3400c000000288100060f6000d0000000900015a89001cc44008e110006d7c0024855002d596008d000005417802306c004292c00004540082898022310004ae1a0081c2c0102808020107003d40000288e8000011800a8530000182004d93800520f000b063000e57600522d000a802800b4000023c00007bc4000515000000810009040006e8e0006b6c801da50003319200494b0004f00001666a000dcc4000e8a8000084800384e000d908000d934006b5c0015aa000186700000000006929800484d000d52a00000d0004c75001ea62003c2160075b8800e76a8003400000cc0000170c800430c801288800000de00780c4006102000304b000c15800860bc004a0b8001400000b82c001692c0080208000049000b42a000a0b000426800184c70000026000908c0068000002241000ac2000078a80000070005660000a41a000608800a7000000648000841600050000040048000487000a002000008000670400000470009c0e00 u.val)%32, Nat.mod_lt _ (by decide)⟩

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem ten_chart_bit : ∀ u : Fin 1023, tenGoodBit u.val = true ↔
    Nat.gcd u.val 1023=1 ∧ (tenClassIndex u).val<7 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

def tenClassShift (u : Fin 1023) : Fin 10 :=
  ⟨(packedTableRead 9 0x980c00133f40135230023a00004482a00333f000919e800007a0029664001a9b00000430023863004f962000eb1400940000134930006d8a000922400002a80119010033c0000531f000db9e001068e004a03c006880000921e801ca5e003fd6800003e800985d00166a30040c760072a5c00791900152fb004cc00003ac3800e45600242f400001de00003a800e863001384500195f6000e320009a518015c00001a010001f46400cf788000000002dd64002ea78013782800fc10000e43e006a38800910000234e00037170006d4bc00006980186c10004646002dc780064828016e6000275320029000011d648023678000002600002a800ab4a8025d19002c208006645c012d00802289000448000087c38010c000021509000021000732f400d25e000ca2c003f90a008d924008f1e001d000002fd74006195c00f36700000aa0009510001436400772f00272a200271de0088b78005d00000006a001c1ae006933800003e8017c09001fc2e0092a64005c4f000608e000fcb2001f80000767a00204c4000d96200004d0005b9d002008d00009f8006c41000ab7d0001ef8001d8000079bc400ed71801c2e0000006200018d000a13d8027c380026d0800928e800006b8010000000017a005cb3400a93900000930010a7a0074cf000649d801308d0046000001981000750000194d5003ad96005ace800000700272740013da000924e0008c760026f2a002d81a001080001359a00160a2004ce6400004c40130978025c0b004b658000048c012b95002532200484000094480012703001bb1500001e4006e1c4005a4280098000010e3c00529d000739d800d200003855e002e2ec006e840000072000f9be006d1e0008371800ee590036e26007731000d40000194c8000948a00541e8000024001f2af000012e003f45c01300c80184710030178008780000a198801fc4400100fa00003f4005800001148b003e520007bc34007079001dcec003a400004eac8000c6f000526f000013e001bb4c008a02801725700208f8005f0f4004a280015c00004a4be003c8f0006e0f8000056002902c008a0ec006d91001c88b00360ac0068b3400c000000288100060f6000d0000000900015a89001cc44008e110006d7c0024855002d596008d000005417802306c004292c00004540082898022310004ae1a0081c2c0102808020107003d40000288e8000011800a8530000182004d93800520f000b063000e57600522d000a802800b4000023c00007bc4000515000000810009040006e8e0006b6c801da50003319200494b0004f00001666a000dcc4000e8a8000084800384e000d908000d934006b5c0015aa000186700000000006929800484d000d52a00000d0004c75001ea62003c2160075b8800e76a8003400000cc0000170c800430c801288800000de00780c4006102000304b000c15800860bc004a0b8001400000b82c001692c0080208000049000b42a000a0b000426800184c70000026000908c0068000002241000ac2000078a80000070005660000a41a000608800a7000000648000841600050000040048000487000a002000008000670400000470009c0e00 u.val)/32%10, Nat.mod_lt _ (by decide)⟩

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem ten_modular_chart : ∀ u : Fin 1023, Nat.gcd u.val 1023=1 →
    u.val=(2^(tenClassShift u).val*tenClassRep (tenClassIndex u))%1023 ∨
    (u.val*tenClassRep (tenClassIndex u))%1023=2^(tenClassShift u).val := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem ten_positive_bound (i : Fin 32) (hi : i.val<7) : diffUnif 10 (tenClassRep i)=4 := by
  obtain ⟨h29,h103,h223⟩ := packed10_all_sporadic_exact
  have h5 : diffUnif 10 5=4 := diffUnif_gold_of_gcd_two (k := 2) (by decide) (by decide)
  have h17 : diffUnif 10 17=4 := diffUnif_gold_of_gcd_two (k := 4) (by decide) (by decide)
  have h13 : diffUnif 10 13=4 := diffUnif_kasami_of_gcd_two (k := 2) (by decide) (by decide) (by decide)
  have h511 : diffUnif 10 511=4 :=
    (diffUnif_eq_of_frobenius_or_inverse_residue (t := 10) (d := 511) (r := 1022) (j := 9)
      (by decide) (by decide) (by decide) (by decide) (Or.inl (by decide))).trans
      (diffUnif_inverse (by decide) (by decide))
  have hcases : ∀ j : Fin 32, j.val < 7 → tenClassRep j=5 ∨ tenClassRep j=13 ∨
      tenClassRep j=17 ∨ tenClassRep j=29 ∨ tenClassRep j=103 ∨
      tenClassRep j=223 ∨ tenClassRep j=511 := by decide +kernel
  rcases hcases i hi with h|h|h|h|h|h|h
  · exact (congrArg (fun e => diffUnif 10 e) h).trans h5
  · exact (congrArg (fun e => diffUnif 10 e) h).trans h13
  · exact (congrArg (fun e => diffUnif 10 e) h).trans h17
  · exact (congrArg (fun e => diffUnif 10 e) h).trans h29
  · exact (congrArg (fun e => diffUnif 10 e) h).trans h103
  · exact (congrArg (fun e => diffUnif 10 e) h).trans h223
  · exact (congrArg (fun e => diffUnif 10 e) h).trans h511

end

section

open OMA.S_oeis_a401119

theorem ten_admissible_residues :
    (Finset.Icc 1 (2^10-2)).filter
      (fun d => Nat.gcd d (2^10-1)=1 ∧ diffUnif 10 d=4) = tenGoodResidues := by
  classical
  ext d
  by_cases hI : d ∈ Finset.Icc 1 1022
  · have hbd := Finset.mem_Icc.mp hI
    let u : Fin 1023 := ⟨d,by omega⟩
    have hu : u.val=d := rfl
    change (d ∈ (Finset.Icc 1 1022).filter (fun j => Nat.gcd j 1023=1 ∧ diffUnif 10 j=4)) ↔ _
    rw [Finset.mem_filter, tenGoodResidues, Finset.mem_filter, and_iff_right hI, and_iff_right hI]
    have hbit := ten_chart_bit u
    rw [hu] at hbit
    rw [hbit]
    constructor
    · rintro ⟨hc,hd⟩
      refine ⟨hc,?_⟩
      by_contra! hbad
      have hpos : ∀ i : Fin 32, tenClassRep i≠0 := by decide +kernel
      have hdu := diffUnif_eq_of_frobenius_or_inverse_residue (t := 10)
        (d := d) (r := tenClassRep (tenClassIndex u)) (j := (tenClassShift u).val)
        (by decide) (by omega) (hpos _) (tenClassShift u).isLt (ten_modular_chart u hc)
      have hno := ten_negative_bound (tenClassIndex u) hbad
      omega
    · rintro ⟨hc,hgood⟩
      have hpos : ∀ i : Fin 32, tenClassRep i≠0 := by decide +kernel
      exact ⟨hc,(diffUnif_eq_of_frobenius_or_inverse_residue (t := 10)
        (d := d) (r := tenClassRep (tenClassIndex u)) (j := (tenClassShift u).val)
        (by decide) (by omega) (hpos _) (tenClassShift u).isLt (ten_modular_chart u hc)).trans
          (ten_positive_bound _ hgood)⟩
  · have hl : d ∉ (Finset.Icc 1 (2^10-2)).filter
        (fun j => Nat.gcd j (2^10-1)=1 ∧ diffUnif 10 j=4) := fun h => hI (Finset.mem_filter.mp h).1
    have hr : d ∉ tenGoodResidues := fun h => hI (Finset.mem_filter.mp h).1
    simp only [hl,hr]

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem ten_good_orbit_count : (tenGoodResidues.image (orbit 10)).card=13 := by
  decide +kernel

end

section

open OMA.S_oeis_a401119

theorem dimension_ten_exact : a 10=13 := by
  unfold a
  rw [ten_admissible_residues,ten_good_orbit_count]

end

section

open OMA.S_oeis_a401119

theorem ten_projection_mod_1023 {n d : ℕ} (hn : 0<n) (hdiv : 10∣n)
    (hd : d ∈ (Finset.Icc 1 (2^n-2)).filter
      (fun j => Nat.gcd j (2^n-1)=1 ∧ diffUnif n j=4)) :
    d%1023 ∈ tenGoodResidues := by
  rw [← ten_admissible_residues]
  exact even_subfield_admissible_residue (by decide) hn (by decide) hdiv hd

end

section

open OMA.S_oeis_a401119

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem ten_good_residues_card : tenGoodResidues.card=130 := by
  decide +kernel

end

end MathFleet.W23.A401119
