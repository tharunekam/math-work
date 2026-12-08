import CompanionFermat
import SameShellData

set_option maxHeartbeats 0
set_option maxRecDepth 1200000
namespace A154258.SameShell
open A154258.LocalCompanion

private def divisor : Nat → Nat
  | 472 => 11
  | 480 => 953
  | 496 => 1069
  | 938 => 3
  | 946 => 7
  | 962 => 3
  | 1048 => 43
  | 1056 => 977
  | 1072 => 7
  | 1074 => 5
  | 1080 => 17
  | 1082 => 3
  | 1088 => 3
  | 1090 => 907
  | 1098 => 1109
  | 1104 => 5
  | 1106 => 3
  | 2174 => 3
  | 2182 => 71
  | 2198 => 3
  | 2234 => 3
  | 2242 => 787
  | 2258 => 3
  | 3394 => 5
  | 3402 => 151
  | 3418 => 1061
  | 3666 => 839
  | 3674 => 3
  | 3690 => 7
  | 4758 => 19
  | 4766 => 3
  | 4782 => 7
  | 4818 => 691
  | 4826 => 3
  | 4842 => 971
  | 5368 => 757
  | 5376 => 937
  | 5392 => 1093
  | 5834 => 3
  | 5842 => 463
  | 5858 => 3
  | 5944 => 7
  | 5952 => 131
  | 5968 => 13
  | 5970 => 137
  | 5976 => 17
  | 5978 => 3
  | 5984 => 3
  | 5986 => 7
  | 5994 => 11
  | 6000 => 7
  | 6002 => 3
  | 6250 => 56087
  | 6258 => 11
  | 6274 => 5
  | 6394 => 5
  | 6402 => 103
  | 6410 => 3
  | 6418 => 17
  | 6426 => 31
  | 6434 => 3
  | 6442 => 71
  | 6860 => 3
  | 6868 => 7
  | 6884 => 3
  | 7342 => 29
  | 7350 => 823
  | 7366 => 271
  | 7402 => 11
  | 7410 => 883
  | 7426 => 947
  | 7470 => 7
  | 7478 => 3
  | 7494 => 5
  | 7614 => 5
  | 7622 => 3
  | 7638 => 7
  | 7758 => 59
  | 7766 => 3
  | 7782 => 1049
  | 7792 => 7
  | 7800 => 877
  | 7816 => 563
  | 7826 => 3
  | 7834 => 7
  | 7842 => 11
  | 7844 => 3
  | 7846 => 17
  | 7850 => 3
  | 7852 => 31
  | 7854 => 5
  | 7858 => 449
  | 7866 => 13
  | 7868 => 3
  | 7870 => 6359
  | 7952 => 3
  | 7960 => 7
  | 7976 => 3
  | 8012 => 3
  | 8020 => 809
  | 8036 => 3
  | 8224 => 5
  | 8232 => 853
  | 8248 => 1031
  | 8368 => 19
  | 8376 => 887
  | 8384 => 3
  | 8392 => 11
  | 8400 => 1249
  | 8408 => 3
  | 8416 => 83
  | 8418 => 709
  | 8426 => 3
  | 8442 => 41
  | 8528 => 3
  | 8536 => 151
  | 8552 => 3
  | 8554 => 5
  | 8560 => 17
  | 8562 => 7
  | 8568 => 11
  | 8570 => 3
  | 8578 => 23
  | 8584 => 5
  | 8586 => 727
  | 8622 => 733
  | 8630 => 3
  | 8646 => 7
  | 8690 => 3
  | 8698 => 13
  | 8706 => 773
  | 8714 => 3
  | 8730 => 7
  | 8766 => 11
  | 8774 => 3
  | 8790 => 1019
  | 8800 => 7
  | 8808 => 23
  | 8824 => 5
  | 8826 => 241
  | 8832 => 11
  | 8834 => 3
  | 8840 => 3
  | 8842 => 7
  | 8850 => 29
  | 8856 => 7
  | 8858 => 3
  | 8866 => 17
  | 8874 => 5
  | 8882 => 3
  | 8884 => 7
  | 8892 => 239
  | 8908 => 29
  | 8910 => 719
  | 8918 => 3
  | 8926 => 7
  | 8934 => 5
  | 8936 => 3
  | 8938 => 19
  | 8942 => 3
  | 8944 => 5
  | 8946 => 23
  | 8950 => 47
  | 8958 => 13
  | 8960 => 3
  | 8962 => 1039
  | 8968 => 7
  | 8970 => 2381
  | 8976 => 19
  | 8978 => 3
  | 8984 => 3
  | 8986 => 11
  | 8992 => 23
  | 8994 => 5
  | 8996 => 3
  | 8998 => 71
  | 9002 => 3
  | 9004 => 5
  | 9006 => 1427
  | 9008 => 3
  | 9010 => 7
  | 9016 => 41
  | 9018 => 6529
  | 9020 => 3
  | 9022 => 997
  | 9024 => 7
  | _ => 0

private def Proper (q v : Nat) : Prop := 1 < q ∧ q < v ∧ v % q = 0
private instance (q v : Nat) : Decidable (Proper q v) := by unfold Proper; infer_instance
private theorem proper_composite {q v : Nat} (h : Proper q v) : ¬v.Prime := by
  rintro pv
  obtain ⟨hq,small,zero⟩ := h
  have hd : q ∣ v := Nat.dvd_of_mod_eq_zero zero
  rcases pv.eq_one_or_self_of_dvd q hd with one|self <;> omega

private def classified (h s t : Nat) : Prop :=
  let u := Nat.fib s + (Nat.fib t)^2
  let q := divisor (9000+h-u)
  u=h ∨ (h=11 ∧ u=59 ∧ ((s=10 ∧ t=3) ∨ (s=9 ∧ t=5))) ∨
    (Proper q (m^2+h-u) ∧ Proper q (B+h-u))

private instance (h s t : Nat) : Decidable (classified h s t) := by unfold classified; infer_instance

private theorem finite_rows :
    ∀ h : Fin 28, (h.val=3 ∨ h.val=11 ∨ h.val=27) →
    ∀ s : Fin 21, ∀ t : Fin 12, 1<s.val → 1<t.val →
      (Nat.fib s.val + (Nat.fib t.val)^2)%2=1 →
      Nat.fib s.val + (Nat.fib t.val)^2<9000 → classified h.val s.val t.val := by
  decide +kernel

private theorem narrow {C h s t v : Nat} (center : C=m^2 ∨ C=B)
    (hh : h=3 ∨ h=11 ∨ h=27) (hs : 1<s) (ht : 1<t) (prime : v.Prime) (odd : Odd v)
    (eq : v + Nat.fib s + (Nat.fib t)^2 = C+h)
    (small : Nat.fib s + (Nat.fib t)^2 < 9000) :
    v=C ∨ (h=11 ∧ ((s=10 ∧ t=3) ∨ (s=9 ∧ t=5)) ∧ v+48=C) := by
  let u := Nat.fib s+(Nat.fib t)^2
  have eq' : v+u=C+h := by dsimp [u]; omega
  have sb : s < 21 := by
    by_contra! g
    have le : 10946 ≤ Nat.fib s := Nat.fib_mono g
    omega
  have tb : t < 12 := by
    by_contra! g
    have le : 144 ≤ Nat.fib t := Nat.fib_mono g
    have sq := Nat.pow_le_pow_left le 2
    omega
  have oc : C%2=1 := by rcases center with e|e <;> rw [e] <;> decide +kernel
  have ov : v%2=1 := Nat.odd_iff.mp odd
  have ou : u%2=1 := by rcases hh with e|e|e <;> omega
  have short : u < 9000 := small
  have cases' := finite_rows ⟨h,by omega⟩ hh ⟨s,sb⟩ ⟨t,tb⟩ hs ht ou short
  change u=h ∨ (h=11 ∧ u=59 ∧ ((s=10 ∧ t=3) ∨ (s=9 ∧ t=5))) ∨
    (Proper (divisor (9000+h-u)) (m^2+h-u) ∧ Proper (divisor (9000+h-u)) (B+h-u)) at cases'
  rcases cases' with e|⟨hh',val,labels⟩|⟨square,free⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨hh',labels,by omega⟩
  · have v' : C+h-u=v := by omega
    rcases center with e|e
    · rw [←e,v'] at square
      exact False.elim (proper_composite square prime)
    · rw [←e,v'] at free
      exact False.elim (proper_composite free prime)

private theorem square_composite : ¬(m^2).Prime :=
  proper_composite (q:=m) (by decide +kernel)

private theorem center_composite : ¬B.Prime :=
  proper_composite (q:=10459) (by decide +kernel)

/-- Each eligible witness to any of the three square-centered inputs must use a shift at least 9000. -/
theorem square_requires_large_shift {h s t v : Nat} (hh : h=3 ∨ h=11 ∨ h=27)
    (hs : 1<s) (ht : 1<t) (prime : v.Prime) (odd : Odd v)
    (eq : v+Nat.fib s+(Nat.fib t)^2 = m^2+h) : 9000 ≤ Nat.fib s+(Nat.fib t)^2 := by
  by_contra! small
  rcases narrow (Or.inl rfl) hh hs ht prime odd eq small with e|⟨_,_,e⟩
  · exact square_composite (e ▸ prime)
  · have ev : v=alternate := by unfold alternate; omega
    exact alternate_composite (ev ▸ prime)

/-- In the nonsquare comparison all eligible shifts below 9000 yield exactly the two original labels of p. -/
theorem small_free_prime_unique {h s t v : Nat} (hh : h=3 ∨ h=11 ∨ h=27)
    (hs : 1<s) (ht : 1<t) (prime : v.Prime) (odd : Odd v)
    (eq : v+Nat.fib s+(Nat.fib t)^2=B+h) (small : Nat.fib s+(Nat.fib t)^2<9000) :
    h=11 ∧ v=p ∧ ((s=10 ∧ t=3) ∨ (s=9 ∧ t=5)) := by
  rcases narrow (Or.inr rfl) hh hs ht prime odd eq small with e|⟨he,labels,e⟩
  · exact False.elim (center_composite (e ▸ prime))
  · unfold B at e
    exact ⟨he,by omega,labels⟩

#print axioms square_requires_large_shift
#print axioms small_free_prime_unique
end A154258.SameShell
