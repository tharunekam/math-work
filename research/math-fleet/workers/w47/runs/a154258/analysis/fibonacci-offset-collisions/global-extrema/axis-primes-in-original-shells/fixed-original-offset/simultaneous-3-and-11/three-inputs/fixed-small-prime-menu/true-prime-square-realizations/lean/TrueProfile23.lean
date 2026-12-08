import ShortProfile

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace A154258.TrueProfile23

private def hint : ℕ → ℕ
  | 472 => 11
  | 480 => 271
  | 496 => 2
  | 938 => 3
  | 946 => 7
  | 962 => 3
  | 1048 => 2
  | 1056 => 127
  | 1072 => 7
  | 1074 => 5
  | 1080 => 17
  | 1082 => 3
  | 1088 => 3
  | 1090 => 971
  | 1098 => 47
  | 1104 => 5
  | 1106 => 3
  | 2174 => 3
  | 2182 => 71
  | 2198 => 3
  | 2234 => 3
  | 2242 => 2
  | 2258 => 3
  | 3394 => 5
  | 3402 => 2
  | 3418 => 2
  | 3666 => 401
  | 3674 => 3
  | 3690 => 7
  | 4758 => 19
  | 4766 => 3
  | 4782 => 7
  | 4818 => 97
  | 4826 => 3
  | 4842 => 2
  | 5368 => 89
  | 5376 => 157
  | 5392 => 61
  | 5834 => 3
  | 5842 => 13
  | 5858 => 3
  | 5944 => 5
  | 5952 => 43
  | 5968 => 53
  | 5970 => 109
  | 5976 => 17
  | 5978 => 3
  | 5984 => 3
  | 5986 => 7
  | 5994 => 5
  | 6000 => 7
  | 6002 => 3
  | 6250 => 2
  | 6258 => 11
  | 6274 => 5
  | 6394 => 5
  | 6402 => 2
  | 6410 => 3
  | 6418 => 17
  | 6426 => 31
  | 6434 => 3
  | 6442 => 71
  | 6860 => 3
  | 6868 => 7
  | 6884 => 3
  | 7342 => 29
  | 7350 => 13
  | 7366 => 107
  | 7402 => 11
  | 7410 => 2
  | 7426 => 293
  | 7470 => 7
  | 7478 => 3
  | 7494 => 5
  | 7614 => 5
  | 7622 => 3
  | 7638 => 7
  | 7758 => 43
  | 7766 => 3
  | 7782 => 2
  | 7792 => 7
  | 7800 => 2
  | 7816 => 2
  | 7826 => 3
  | 7834 => 5
  | 7842 => 11
  | 7844 => 3
  | 7846 => 17
  | 7850 => 3
  | 7852 => 31
  | 7854 => 5
  | 7858 => 2
  | 7866 => 47
  | 7868 => 3
  | 7870 => 13
  | 7952 => 3
  | 7960 => 7
  | 7976 => 3
  | 8012 => 3
  | 8020 => 2
  | 8036 => 3
  | 8224 => 5
  | 8232 => 2
  | 8368 => 19
  | 8376 => 2
  | 8384 => 3
  | 8392 => 11
  | 8400 => 331
  | 8408 => 3
  | 8416 => 13
  | 8418 => 37
  | 8426 => 3
  | 8442 => 13
  | 8528 => 3
  | 8536 => 223
  | 8552 => 3
  | 8554 => 5
  | 8560 => 17
  | 8562 => 7
  | 8568 => 11
  | 8570 => 3
  | 8578 => 23
  | 8584 => 5
  | 8586 => 109
  | 8622 => 853
  | 8630 => 3
  | 8646 => 7
  | 8690 => 3
  | 8698 => 97
  | 8706 => 2
  | 8714 => 3
  | 8730 => 7
  | 8766 => 11
  | 8774 => 3
  | 8790 => 43
  | 8800 => 7
  | 8808 => 23
  | 8824 => 5
  | 8826 => 2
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
  | 8884 => 5
  | 8892 => 97
  | 8908 => 29
  | 8910 => 13
  | 8918 => 3
  | 8926 => 7
  | 8934 => 5
  | 8936 => 3
  | 8938 => 19
  | 8942 => 3
  | 8944 => 5
  | 8946 => 23
  | 8950 => 449
  | 8952 => 239
  | 8958 => 181
  | 8960 => 3
  | 8962 => 13
  | 8968 => 7
  | 8970 => 593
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
  | 9006 => 2
  | 9008 => 3
  | 9010 => 7
  | 9016 => 41
  | 9018 => 2
  | 9020 => 3
  | 9022 => 109
  | 9024 => 5
  | _ => 0

def profile : ShortProfile.Profile where
  root := 100000097695309892355118303959361
  labels := [(10000019539071522844598624091709371388555948404997110489139527569,27,15,7)]
  hint := hint

theorem checked : ShortProfile.Checked profile := by decide +kernel

theorem complete {h i j n : ℕ} (hh : h=3 ∨ h=11 ∨ h=27) (hi : 1 < i) (hj : 1 < j)
    (prime : n.Prime) (odd : Odd n) (represented : n+Nat.fib i+(Nat.fib j)^2=profile.root^2+h)
    (short : Nat.fib i+(Nat.fib j)^2 < 9000) : (n,h,i,j) ∈ profile.labels :=
  ShortProfile.exact_short_fiber profile checked (by decide +kernel) (by decide +kernel)
    hh hi hj prime odd represented short

theorem positive_labels :
    ∀ q ∈ profile.labels, Odd q.1 ∧ 1 < q.2.2.1 ∧ 1 < q.2.2.2 ∧
      (Odd (Nat.fib q.2.2.1) ∨ Odd (Nat.fib q.2.2.2)) ∧
      q.1+Nat.fib q.2.2.1+(Nat.fib q.2.2.2)^2=profile.root^2+q.2.1 := by
  have finite : profile.labels.all (fun q => decide (ShortProfile.Factual profile.root q)) = true := by decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp finite q hq)

/-- Every listed positive occurrence lies in the original offset and shift range. -/
theorem positive_short_conditions :
    ∀ q ∈ profile.labels, ShortProfile.InOriginalShortRange q := by
  have finite : profile.labels.all (fun q => decide (ShortProfile.InOriginalShortRange q)) = true := by
    decide +kernel
  intro q hq
  exact of_decide_eq_true (List.all_eq_true.mp finite q hq)

#print axioms checked
#print axioms complete
#print axioms positive_labels
#print axioms positive_short_conditions

end A154258.TrueProfile23
