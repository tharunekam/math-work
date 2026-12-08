import Extrema

namespace FourTermInterval.OuterTwenty
open FourTermInterval.Extrema
set_option maxRecDepth 131072
set_option maxHeartbeats 0

def fourteen : List Nat := [6003255,6003259,7033703,7220461,7452855,7461431,
  7562603,7576119,7744743,7744749,7744967,7769799]

private theorem count_le_length (s : Nat → Bool) (a n : Nat) : count s a n ≤ n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    have h := ih (a+1)
    cases bit : s a <;> simp [count,bit] <;> omega

theorem split_count (s : Nat → Bool) (a n m : Nat) :
    count s a (n+m) = count s a n + count s (a+n) m := by
  induction n generalizing a with
  | zero => simp [count]
  | succ k ih =>
    have finish : a+1+k = a+(k+1) := by omega
    cases bit : s a <;> simp [Nat.succ_add,count,bit,ih,finish,Nat.add_assoc] <;> omega

theorem count_equal {s t : Nat → Bool} (a n : Nat)
    (same : ∀ i, a ≤ i → i < a+n → s i = t i) : count s a n = count t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ k ih =>
    have h := same a (by omega) (by omega)
    have tail := ih (a+1) (fun i lo hi => same i (by omega) (by omega))
    simp only [count,h,tail]

theorem count_sub {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true) :
    count s a n ≤ count t a n := by
  induction n generalizing a with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have tail := ih (a+1) (fun i lo hi chosen => sub i (by omega) (by omega) chosen)
    have h := sub a (by omega) (by omega)
    cases x : s a <;> cases y : t a <;> simp [count,x,y] at h ⊢ <;> omega

theorem same_masks {s t : Nat → Bool} (a n : Nat)
    (sub : ∀ i, a ≤ i → i < a+n → s i = true → t i = true)
    (eq : count s a n = count t a n) : mask s a n = mask t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have rest (i : Nat) (lo : a+1 ≤ i) (hi : i < a+1+n) (on : s i = true) : t i = true :=
      sub i (by omega) (by omega) on
    have bound := count_sub (s := s) (t := t) (a+1) n rest
    cases x : s a <;> cases y : t a
    · simp [count,x,y] at eq
      simp [mask,x,y,ih (a+1) rest eq]
    · simp [count,x,y] at eq
      omega
    · have yes := sub a (Nat.le_refl _) (by omega) x
      simp [y] at yes
    · simp [count,x,y] at eq
      simp [mask,x,y,ih (a+1) rest eq]

private theorem splitPrefix (r i : Nat) (previous : List Nat) (code need : Nat)
    (without : classify id fourteen r (i+1) previous code need = true)
    (withSite : allowed previous i = true →
      classify id fourteen r (i+1) (i::previous) (code+2^i) (need-1) = true) :
    classify id fourteen (r+1) i previous code need = true := by
  cases site : allowed previous i with
  | false => simp [classify, without, site]
  | true => simp [classify, without, site, withSite site]

private theorem prefix8_0 : classify id fourteen 15 8 [] 0 14 = true :=
by decide +kernel

private theorem prefix8_128 : classify id fourteen 15 8 [7] 128 13 = true :=
by decide +kernel

private theorem prefix7_0 : classify id fourteen 16 7 [] 0 14 = true :=
by
  apply splitPrefix 15 7 [] 0 14
  · exact prefix8_0
  · exact fun _ => prefix8_128

private theorem prefix8_64 : classify id fourteen 15 8 [6] 64 13 = true :=
by decide +kernel

private theorem prefix8_192 : classify id fourteen 15 8 [7,6] 192 12 = true :=
by decide +kernel

private theorem prefix7_64 : classify id fourteen 16 7 [6] 64 13 = true :=
by
  apply splitPrefix 15 7 [6] 64 13
  · exact prefix8_64
  · exact fun _ => prefix8_192

private theorem prefix6_0 : classify id fourteen 17 6 [] 0 14 = true :=
by
  apply splitPrefix 16 6 [] 0 14
  · exact prefix7_0
  · exact fun _ => prefix7_64

private theorem prefix8_32 : classify id fourteen 15 8 [5] 32 13 = true :=
by decide +kernel

private theorem prefix8_160 : classify id fourteen 15 8 [7,5] 160 12 = true :=
by decide +kernel

private theorem prefix7_32 : classify id fourteen 16 7 [5] 32 13 = true :=
by
  apply splitPrefix 15 7 [5] 32 13
  · exact prefix8_32
  · exact fun _ => prefix8_160

private theorem prefix8_96 : classify id fourteen 15 8 [6,5] 96 12 = true :=
by decide +kernel

private theorem prefix8_224 : classify id fourteen 15 8 [7,6,5] 224 11 = true :=
by decide +kernel

private theorem prefix7_96 : classify id fourteen 16 7 [6,5] 96 12 = true :=
by
  apply splitPrefix 15 7 [6,5] 96 12
  · exact prefix8_96
  · exact fun _ => prefix8_224

private theorem prefix6_32 : classify id fourteen 17 6 [5] 32 13 = true :=
by
  apply splitPrefix 16 6 [5] 32 13
  · exact prefix7_32
  · exact fun _ => prefix7_96

private theorem prefix5_0 : classify id fourteen 18 5 [] 0 14 = true :=
by
  apply splitPrefix 17 5 [] 0 14
  · exact prefix6_0
  · exact fun _ => prefix6_32

private theorem prefix8_16 : classify id fourteen 15 8 [4] 16 13 = true :=
by decide +kernel

private theorem prefix8_144 : classify id fourteen 15 8 [7,4] 144 12 = true :=
by decide +kernel

private theorem prefix7_16 : classify id fourteen 16 7 [4] 16 13 = true :=
by
  apply splitPrefix 15 7 [4] 16 13
  · exact prefix8_16
  · exact fun _ => prefix8_144

private theorem prefix8_80 : classify id fourteen 15 8 [6,4] 80 12 = true :=
by decide +kernel

private theorem prefix8_208 : classify id fourteen 15 8 [7,6,4] 208 11 = true :=
by decide +kernel

private theorem prefix7_80 : classify id fourteen 16 7 [6,4] 80 12 = true :=
by
  apply splitPrefix 15 7 [6,4] 80 12
  · exact prefix8_80
  · exact fun _ => prefix8_208

private theorem prefix6_16 : classify id fourteen 17 6 [4] 16 13 = true :=
by
  apply splitPrefix 16 6 [4] 16 13
  · exact prefix7_16
  · exact fun _ => prefix7_80

private theorem prefix8_48 : classify id fourteen 15 8 [5,4] 48 12 = true :=
by decide +kernel

private theorem prefix8_176 : classify id fourteen 15 8 [7,5,4] 176 11 = true :=
by decide +kernel

private theorem prefix7_48 : classify id fourteen 16 7 [5,4] 48 12 = true :=
by
  apply splitPrefix 15 7 [5,4] 48 12
  · exact prefix8_48
  · exact fun _ => prefix8_176

private theorem prefix8_112 : classify id fourteen 15 8 [6,5,4] 112 11 = true :=
by decide +kernel

private theorem prefix7_112 : classify id fourteen 16 7 [6,5,4] 112 11 = true :=
by
  apply splitPrefix 15 7 [6,5,4] 112 11
  · exact prefix8_112
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,4] 7 ≠ true) h)

private theorem prefix6_48 : classify id fourteen 17 6 [5,4] 48 12 = true :=
by
  apply splitPrefix 16 6 [5,4] 48 12
  · exact prefix7_48
  · exact fun _ => prefix7_112

private theorem prefix5_16 : classify id fourteen 18 5 [4] 16 13 = true :=
by
  apply splitPrefix 17 5 [4] 16 13
  · exact prefix6_16
  · exact fun _ => prefix6_48

private theorem prefix4_0 : classify id fourteen 19 4 [] 0 14 = true :=
by
  apply splitPrefix 18 4 [] 0 14
  · exact prefix5_0
  · exact fun _ => prefix5_16

private theorem prefix8_8 : classify id fourteen 15 8 [3] 8 13 = true :=
by decide +kernel

private theorem prefix8_136 : classify id fourteen 15 8 [7,3] 136 12 = true :=
by decide +kernel

private theorem prefix7_8 : classify id fourteen 16 7 [3] 8 13 = true :=
by
  apply splitPrefix 15 7 [3] 8 13
  · exact prefix8_8
  · exact fun _ => prefix8_136

private theorem prefix8_72 : classify id fourteen 15 8 [6,3] 72 12 = true :=
by decide +kernel

private theorem prefix8_200 : classify id fourteen 15 8 [7,6,3] 200 11 = true :=
by decide +kernel

private theorem prefix7_72 : classify id fourteen 16 7 [6,3] 72 12 = true :=
by
  apply splitPrefix 15 7 [6,3] 72 12
  · exact prefix8_72
  · exact fun _ => prefix8_200

private theorem prefix6_8 : classify id fourteen 17 6 [3] 8 13 = true :=
by
  apply splitPrefix 16 6 [3] 8 13
  · exact prefix7_8
  · exact fun _ => prefix7_72

private theorem prefix8_40 : classify id fourteen 15 8 [5,3] 40 12 = true :=
by decide +kernel

private theorem prefix8_168 : classify id fourteen 15 8 [7,5,3] 168 11 = true :=
by decide +kernel

private theorem prefix7_40 : classify id fourteen 16 7 [5,3] 40 12 = true :=
by
  apply splitPrefix 15 7 [5,3] 40 12
  · exact prefix8_40
  · exact fun _ => prefix8_168

private theorem prefix8_104 : classify id fourteen 15 8 [6,5,3] 104 11 = true :=
by decide +kernel

private theorem prefix8_232 : classify id fourteen 15 8 [7,6,5,3] 232 10 = true :=
by decide +kernel

private theorem prefix7_104 : classify id fourteen 16 7 [6,5,3] 104 11 = true :=
by
  apply splitPrefix 15 7 [6,5,3] 104 11
  · exact prefix8_104
  · exact fun _ => prefix8_232

private theorem prefix6_40 : classify id fourteen 17 6 [5,3] 40 12 = true :=
by
  apply splitPrefix 16 6 [5,3] 40 12
  · exact prefix7_40
  · exact fun _ => prefix7_104

private theorem prefix5_8 : classify id fourteen 18 5 [3] 8 13 = true :=
by
  apply splitPrefix 17 5 [3] 8 13
  · exact prefix6_8
  · exact fun _ => prefix6_40

private theorem prefix8_24 : classify id fourteen 15 8 [4,3] 24 12 = true :=
by decide +kernel

private theorem prefix8_152 : classify id fourteen 15 8 [7,4,3] 152 11 = true :=
by decide +kernel

private theorem prefix7_24 : classify id fourteen 16 7 [4,3] 24 12 = true :=
by
  apply splitPrefix 15 7 [4,3] 24 12
  · exact prefix8_24
  · exact fun _ => prefix8_152

private theorem prefix8_88 : classify id fourteen 15 8 [6,4,3] 88 11 = true :=
by decide +kernel

private theorem prefix8_216 : classify id fourteen 15 8 [7,6,4,3] 216 10 = true :=
by decide +kernel

private theorem prefix7_88 : classify id fourteen 16 7 [6,4,3] 88 11 = true :=
by
  apply splitPrefix 15 7 [6,4,3] 88 11
  · exact prefix8_88
  · exact fun _ => prefix8_216

private theorem prefix6_24 : classify id fourteen 17 6 [4,3] 24 12 = true :=
by
  apply splitPrefix 16 6 [4,3] 24 12
  · exact prefix7_24
  · exact fun _ => prefix7_88

private theorem prefix8_56 : classify id fourteen 15 8 [5,4,3] 56 11 = true :=
by decide +kernel

private theorem prefix8_184 : classify id fourteen 15 8 [7,5,4,3] 184 10 = true :=
by decide +kernel

private theorem prefix7_56 : classify id fourteen 16 7 [5,4,3] 56 11 = true :=
by
  apply splitPrefix 15 7 [5,4,3] 56 11
  · exact prefix8_56
  · exact fun _ => prefix8_184

private theorem prefix6_56 : classify id fourteen 17 6 [5,4,3] 56 11 = true :=
by
  apply splitPrefix 16 6 [5,4,3] 56 11
  · exact prefix7_56
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,3] 6 ≠ true) h)

private theorem prefix5_24 : classify id fourteen 18 5 [4,3] 24 12 = true :=
by
  apply splitPrefix 17 5 [4,3] 24 12
  · exact prefix6_24
  · exact fun _ => prefix6_56

private theorem prefix4_8 : classify id fourteen 19 4 [3] 8 13 = true :=
by
  apply splitPrefix 18 4 [3] 8 13
  · exact prefix5_8
  · exact fun _ => prefix5_24

private theorem prefix3_0 : classify id fourteen 20 3 [] 0 14 = true :=
by
  apply splitPrefix 19 3 [] 0 14
  · exact prefix4_0
  · exact fun _ => prefix4_8

private theorem prefix8_4 : classify id fourteen 15 8 [2] 4 13 = true :=
by decide +kernel

private theorem prefix8_132 : classify id fourteen 15 8 [7,2] 132 12 = true :=
by decide +kernel

private theorem prefix7_4 : classify id fourteen 16 7 [2] 4 13 = true :=
by
  apply splitPrefix 15 7 [2] 4 13
  · exact prefix8_4
  · exact fun _ => prefix8_132

private theorem prefix8_68 : classify id fourteen 15 8 [6,2] 68 12 = true :=
by decide +kernel

private theorem prefix8_196 : classify id fourteen 15 8 [7,6,2] 196 11 = true :=
by decide +kernel

private theorem prefix7_68 : classify id fourteen 16 7 [6,2] 68 12 = true :=
by
  apply splitPrefix 15 7 [6,2] 68 12
  · exact prefix8_68
  · exact fun _ => prefix8_196

private theorem prefix6_4 : classify id fourteen 17 6 [2] 4 13 = true :=
by
  apply splitPrefix 16 6 [2] 4 13
  · exact prefix7_4
  · exact fun _ => prefix7_68

private theorem prefix8_36 : classify id fourteen 15 8 [5,2] 36 12 = true :=
by decide +kernel

private theorem prefix8_164 : classify id fourteen 15 8 [7,5,2] 164 11 = true :=
by decide +kernel

private theorem prefix7_36 : classify id fourteen 16 7 [5,2] 36 12 = true :=
by
  apply splitPrefix 15 7 [5,2] 36 12
  · exact prefix8_36
  · exact fun _ => prefix8_164

private theorem prefix8_100 : classify id fourteen 15 8 [6,5,2] 100 11 = true :=
by decide +kernel

private theorem prefix8_228 : classify id fourteen 15 8 [7,6,5,2] 228 10 = true :=
by decide +kernel

private theorem prefix7_100 : classify id fourteen 16 7 [6,5,2] 100 11 = true :=
by
  apply splitPrefix 15 7 [6,5,2] 100 11
  · exact prefix8_100
  · exact fun _ => prefix8_228

private theorem prefix6_36 : classify id fourteen 17 6 [5,2] 36 12 = true :=
by
  apply splitPrefix 16 6 [5,2] 36 12
  · exact prefix7_36
  · exact fun _ => prefix7_100

private theorem prefix5_4 : classify id fourteen 18 5 [2] 4 13 = true :=
by
  apply splitPrefix 17 5 [2] 4 13
  · exact prefix6_4
  · exact fun _ => prefix6_36

private theorem prefix8_20 : classify id fourteen 15 8 [4,2] 20 12 = true :=
by decide +kernel

private theorem prefix8_148 : classify id fourteen 15 8 [7,4,2] 148 11 = true :=
by decide +kernel

private theorem prefix7_20 : classify id fourteen 16 7 [4,2] 20 12 = true :=
by
  apply splitPrefix 15 7 [4,2] 20 12
  · exact prefix8_20
  · exact fun _ => prefix8_148

private theorem prefix8_84 : classify id fourteen 15 8 [6,4,2] 84 11 = true :=
by decide +kernel

private theorem prefix8_212 : classify id fourteen 15 8 [7,6,4,2] 212 10 = true :=
by decide +kernel

private theorem prefix7_84 : classify id fourteen 16 7 [6,4,2] 84 11 = true :=
by
  apply splitPrefix 15 7 [6,4,2] 84 11
  · exact prefix8_84
  · exact fun _ => prefix8_212

private theorem prefix6_20 : classify id fourteen 17 6 [4,2] 20 12 = true :=
by
  apply splitPrefix 16 6 [4,2] 20 12
  · exact prefix7_20
  · exact fun _ => prefix7_84

private theorem prefix8_52 : classify id fourteen 15 8 [5,4,2] 52 11 = true :=
by decide +kernel

private theorem prefix8_180 : classify id fourteen 15 8 [7,5,4,2] 180 10 = true :=
by decide +kernel

private theorem prefix7_52 : classify id fourteen 16 7 [5,4,2] 52 11 = true :=
by
  apply splitPrefix 15 7 [5,4,2] 52 11
  · exact prefix8_52
  · exact fun _ => prefix8_180

private theorem prefix8_116 : classify id fourteen 15 8 [6,5,4,2] 116 10 = true :=
by decide +kernel

private theorem prefix7_116 : classify id fourteen 16 7 [6,5,4,2] 116 10 = true :=
by
  apply splitPrefix 15 7 [6,5,4,2] 116 10
  · exact prefix8_116
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,4,2] 7 ≠ true) h)

private theorem prefix6_52 : classify id fourteen 17 6 [5,4,2] 52 11 = true :=
by
  apply splitPrefix 16 6 [5,4,2] 52 11
  · exact prefix7_52
  · exact fun _ => prefix7_116

private theorem prefix5_20 : classify id fourteen 18 5 [4,2] 20 12 = true :=
by
  apply splitPrefix 17 5 [4,2] 20 12
  · exact prefix6_20
  · exact fun _ => prefix6_52

private theorem prefix4_4 : classify id fourteen 19 4 [2] 4 13 = true :=
by
  apply splitPrefix 18 4 [2] 4 13
  · exact prefix5_4
  · exact fun _ => prefix5_20

private theorem prefix8_12 : classify id fourteen 15 8 [3,2] 12 12 = true :=
by decide +kernel

private theorem prefix8_140 : classify id fourteen 15 8 [7,3,2] 140 11 = true :=
by decide +kernel

private theorem prefix7_12 : classify id fourteen 16 7 [3,2] 12 12 = true :=
by
  apply splitPrefix 15 7 [3,2] 12 12
  · exact prefix8_12
  · exact fun _ => prefix8_140

private theorem prefix8_76 : classify id fourteen 15 8 [6,3,2] 76 11 = true :=
by decide +kernel

private theorem prefix8_204 : classify id fourteen 15 8 [7,6,3,2] 204 10 = true :=
by decide +kernel

private theorem prefix7_76 : classify id fourteen 16 7 [6,3,2] 76 11 = true :=
by
  apply splitPrefix 15 7 [6,3,2] 76 11
  · exact prefix8_76
  · exact fun _ => prefix8_204

private theorem prefix6_12 : classify id fourteen 17 6 [3,2] 12 12 = true :=
by
  apply splitPrefix 16 6 [3,2] 12 12
  · exact prefix7_12
  · exact fun _ => prefix7_76

private theorem prefix8_44 : classify id fourteen 15 8 [5,3,2] 44 11 = true :=
by decide +kernel

private theorem prefix8_172 : classify id fourteen 15 8 [7,5,3,2] 172 10 = true :=
by decide +kernel

private theorem prefix7_44 : classify id fourteen 16 7 [5,3,2] 44 11 = true :=
by
  apply splitPrefix 15 7 [5,3,2] 44 11
  · exact prefix8_44
  · exact fun _ => prefix8_172

private theorem prefix8_108 : classify id fourteen 15 8 [6,5,3,2] 108 10 = true :=
by decide +kernel

private theorem prefix8_236 : classify id fourteen 15 8 [7,6,5,3,2] 236 9 = true :=
by decide +kernel

private theorem prefix7_108 : classify id fourteen 16 7 [6,5,3,2] 108 10 = true :=
by
  apply splitPrefix 15 7 [6,5,3,2] 108 10
  · exact prefix8_108
  · exact fun _ => prefix8_236

private theorem prefix6_44 : classify id fourteen 17 6 [5,3,2] 44 11 = true :=
by
  apply splitPrefix 16 6 [5,3,2] 44 11
  · exact prefix7_44
  · exact fun _ => prefix7_108

private theorem prefix5_12 : classify id fourteen 18 5 [3,2] 12 12 = true :=
by
  apply splitPrefix 17 5 [3,2] 12 12
  · exact prefix6_12
  · exact fun _ => prefix6_44

private theorem prefix8_28 : classify id fourteen 15 8 [4,3,2] 28 11 = true :=
by decide +kernel

private theorem prefix8_156 : classify id fourteen 15 8 [7,4,3,2] 156 10 = true :=
by decide +kernel

private theorem prefix7_28 : classify id fourteen 16 7 [4,3,2] 28 11 = true :=
by
  apply splitPrefix 15 7 [4,3,2] 28 11
  · exact prefix8_28
  · exact fun _ => prefix8_156

private theorem prefix8_92 : classify id fourteen 15 8 [6,4,3,2] 92 10 = true :=
by decide +kernel

private theorem prefix8_220 : classify id fourteen 15 8 [7,6,4,3,2] 220 9 = true :=
by decide +kernel

private theorem prefix7_92 : classify id fourteen 16 7 [6,4,3,2] 92 10 = true :=
by
  apply splitPrefix 15 7 [6,4,3,2] 92 10
  · exact prefix8_92
  · exact fun _ => prefix8_220

private theorem prefix6_28 : classify id fourteen 17 6 [4,3,2] 28 11 = true :=
by
  apply splitPrefix 16 6 [4,3,2] 28 11
  · exact prefix7_28
  · exact fun _ => prefix7_92

private theorem prefix5_28 : classify id fourteen 18 5 [4,3,2] 28 11 = true :=
by
  apply splitPrefix 17 5 [4,3,2] 28 11
  · exact prefix6_28
  · intro h
    exact False.elim ((by decide +kernel : allowed [4,3,2] 5 ≠ true) h)

private theorem prefix4_12 : classify id fourteen 19 4 [3,2] 12 12 = true :=
by
  apply splitPrefix 18 4 [3,2] 12 12
  · exact prefix5_12
  · exact fun _ => prefix5_28

private theorem prefix3_4 : classify id fourteen 20 3 [2] 4 13 = true :=
by
  apply splitPrefix 19 3 [2] 4 13
  · exact prefix4_4
  · exact fun _ => prefix4_12

private theorem prefix2_0 : classify id fourteen 21 2 [] 0 14 = true :=
by
  apply splitPrefix 20 2 [] 0 14
  · exact prefix3_0
  · exact fun _ => prefix3_4

private theorem prefix8_2 : classify id fourteen 15 8 [1] 2 13 = true :=
by decide +kernel

private theorem prefix8_130 : classify id fourteen 15 8 [7,1] 130 12 = true :=
by decide +kernel

private theorem prefix7_2 : classify id fourteen 16 7 [1] 2 13 = true :=
by
  apply splitPrefix 15 7 [1] 2 13
  · exact prefix8_2
  · exact fun _ => prefix8_130

private theorem prefix8_66 : classify id fourteen 15 8 [6,1] 66 12 = true :=
by decide +kernel

private theorem prefix8_194 : classify id fourteen 15 8 [7,6,1] 194 11 = true :=
by decide +kernel

private theorem prefix7_66 : classify id fourteen 16 7 [6,1] 66 12 = true :=
by
  apply splitPrefix 15 7 [6,1] 66 12
  · exact prefix8_66
  · exact fun _ => prefix8_194

private theorem prefix6_2 : classify id fourteen 17 6 [1] 2 13 = true :=
by
  apply splitPrefix 16 6 [1] 2 13
  · exact prefix7_2
  · exact fun _ => prefix7_66

private theorem prefix8_34 : classify id fourteen 15 8 [5,1] 34 12 = true :=
by decide +kernel

private theorem prefix8_162 : classify id fourteen 15 8 [7,5,1] 162 11 = true :=
by decide +kernel

private theorem prefix7_34 : classify id fourteen 16 7 [5,1] 34 12 = true :=
by
  apply splitPrefix 15 7 [5,1] 34 12
  · exact prefix8_34
  · exact fun _ => prefix8_162

private theorem prefix8_98 : classify id fourteen 15 8 [6,5,1] 98 11 = true :=
by decide +kernel

private theorem prefix8_226 : classify id fourteen 15 8 [7,6,5,1] 226 10 = true :=
by decide +kernel

private theorem prefix7_98 : classify id fourteen 16 7 [6,5,1] 98 11 = true :=
by
  apply splitPrefix 15 7 [6,5,1] 98 11
  · exact prefix8_98
  · exact fun _ => prefix8_226

private theorem prefix6_34 : classify id fourteen 17 6 [5,1] 34 12 = true :=
by
  apply splitPrefix 16 6 [5,1] 34 12
  · exact prefix7_34
  · exact fun _ => prefix7_98

private theorem prefix5_2 : classify id fourteen 18 5 [1] 2 13 = true :=
by
  apply splitPrefix 17 5 [1] 2 13
  · exact prefix6_2
  · exact fun _ => prefix6_34

private theorem prefix8_18 : classify id fourteen 15 8 [4,1] 18 12 = true :=
by decide +kernel

private theorem prefix8_146 : classify id fourteen 15 8 [7,4,1] 146 11 = true :=
by decide +kernel

private theorem prefix7_18 : classify id fourteen 16 7 [4,1] 18 12 = true :=
by
  apply splitPrefix 15 7 [4,1] 18 12
  · exact prefix8_18
  · exact fun _ => prefix8_146

private theorem prefix8_82 : classify id fourteen 15 8 [6,4,1] 82 11 = true :=
by decide +kernel

private theorem prefix8_210 : classify id fourteen 15 8 [7,6,4,1] 210 10 = true :=
by decide +kernel

private theorem prefix7_82 : classify id fourteen 16 7 [6,4,1] 82 11 = true :=
by
  apply splitPrefix 15 7 [6,4,1] 82 11
  · exact prefix8_82
  · exact fun _ => prefix8_210

private theorem prefix6_18 : classify id fourteen 17 6 [4,1] 18 12 = true :=
by
  apply splitPrefix 16 6 [4,1] 18 12
  · exact prefix7_18
  · exact fun _ => prefix7_82

private theorem prefix8_50 : classify id fourteen 15 8 [5,4,1] 50 11 = true :=
by decide +kernel

private theorem prefix8_178 : classify id fourteen 15 8 [7,5,4,1] 178 10 = true :=
by decide +kernel

private theorem prefix7_50 : classify id fourteen 16 7 [5,4,1] 50 11 = true :=
by
  apply splitPrefix 15 7 [5,4,1] 50 11
  · exact prefix8_50
  · exact fun _ => prefix8_178

private theorem prefix8_114 : classify id fourteen 15 8 [6,5,4,1] 114 10 = true :=
by decide +kernel

private theorem prefix7_114 : classify id fourteen 16 7 [6,5,4,1] 114 10 = true :=
by
  apply splitPrefix 15 7 [6,5,4,1] 114 10
  · exact prefix8_114
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,4,1] 7 ≠ true) h)

private theorem prefix6_50 : classify id fourteen 17 6 [5,4,1] 50 11 = true :=
by
  apply splitPrefix 16 6 [5,4,1] 50 11
  · exact prefix7_50
  · exact fun _ => prefix7_114

private theorem prefix5_18 : classify id fourteen 18 5 [4,1] 18 12 = true :=
by
  apply splitPrefix 17 5 [4,1] 18 12
  · exact prefix6_18
  · exact fun _ => prefix6_50

private theorem prefix4_2 : classify id fourteen 19 4 [1] 2 13 = true :=
by
  apply splitPrefix 18 4 [1] 2 13
  · exact prefix5_2
  · exact fun _ => prefix5_18

private theorem prefix8_10 : classify id fourteen 15 8 [3,1] 10 12 = true :=
by decide +kernel

private theorem prefix8_138 : classify id fourteen 15 8 [7,3,1] 138 11 = true :=
by decide +kernel

private theorem prefix7_10 : classify id fourteen 16 7 [3,1] 10 12 = true :=
by
  apply splitPrefix 15 7 [3,1] 10 12
  · exact prefix8_10
  · exact fun _ => prefix8_138

private theorem prefix8_74 : classify id fourteen 15 8 [6,3,1] 74 11 = true :=
by decide +kernel

private theorem prefix8_202 : classify id fourteen 15 8 [7,6,3,1] 202 10 = true :=
by decide +kernel

private theorem prefix7_74 : classify id fourteen 16 7 [6,3,1] 74 11 = true :=
by
  apply splitPrefix 15 7 [6,3,1] 74 11
  · exact prefix8_74
  · exact fun _ => prefix8_202

private theorem prefix6_10 : classify id fourteen 17 6 [3,1] 10 12 = true :=
by
  apply splitPrefix 16 6 [3,1] 10 12
  · exact prefix7_10
  · exact fun _ => prefix7_74

private theorem prefix8_42 : classify id fourteen 15 8 [5,3,1] 42 11 = true :=
by decide +kernel

private theorem prefix7_42 : classify id fourteen 16 7 [5,3,1] 42 11 = true :=
by
  apply splitPrefix 15 7 [5,3,1] 42 11
  · exact prefix8_42
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,3,1] 7 ≠ true) h)

private theorem prefix8_106 : classify id fourteen 15 8 [6,5,3,1] 106 10 = true :=
by decide +kernel

private theorem prefix7_106 : classify id fourteen 16 7 [6,5,3,1] 106 10 = true :=
by
  apply splitPrefix 15 7 [6,5,3,1] 106 10
  · exact prefix8_106
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,3,1] 7 ≠ true) h)

private theorem prefix6_42 : classify id fourteen 17 6 [5,3,1] 42 11 = true :=
by
  apply splitPrefix 16 6 [5,3,1] 42 11
  · exact prefix7_42
  · exact fun _ => prefix7_106

private theorem prefix5_10 : classify id fourteen 18 5 [3,1] 10 12 = true :=
by
  apply splitPrefix 17 5 [3,1] 10 12
  · exact prefix6_10
  · exact fun _ => prefix6_42

private theorem prefix8_26 : classify id fourteen 15 8 [4,3,1] 26 11 = true :=
by decide +kernel

private theorem prefix8_154 : classify id fourteen 15 8 [7,4,3,1] 154 10 = true :=
by decide +kernel

private theorem prefix7_26 : classify id fourteen 16 7 [4,3,1] 26 11 = true :=
by
  apply splitPrefix 15 7 [4,3,1] 26 11
  · exact prefix8_26
  · exact fun _ => prefix8_154

private theorem prefix8_90 : classify id fourteen 15 8 [6,4,3,1] 90 10 = true :=
by decide +kernel

private theorem prefix8_218 : classify id fourteen 15 8 [7,6,4,3,1] 218 9 = true :=
by decide +kernel

private theorem prefix7_90 : classify id fourteen 16 7 [6,4,3,1] 90 10 = true :=
by
  apply splitPrefix 15 7 [6,4,3,1] 90 10
  · exact prefix8_90
  · exact fun _ => prefix8_218

private theorem prefix6_26 : classify id fourteen 17 6 [4,3,1] 26 11 = true :=
by
  apply splitPrefix 16 6 [4,3,1] 26 11
  · exact prefix7_26
  · exact fun _ => prefix7_90

private theorem prefix8_58 : classify id fourteen 15 8 [5,4,3,1] 58 10 = true :=
by decide +kernel

private theorem prefix7_58 : classify id fourteen 16 7 [5,4,3,1] 58 10 = true :=
by
  apply splitPrefix 15 7 [5,4,3,1] 58 10
  · exact prefix8_58
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,3,1] 7 ≠ true) h)

private theorem prefix6_58 : classify id fourteen 17 6 [5,4,3,1] 58 10 = true :=
by
  apply splitPrefix 16 6 [5,4,3,1] 58 10
  · exact prefix7_58
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,3,1] 6 ≠ true) h)

private theorem prefix5_26 : classify id fourteen 18 5 [4,3,1] 26 11 = true :=
by
  apply splitPrefix 17 5 [4,3,1] 26 11
  · exact prefix6_26
  · exact fun _ => prefix6_58

private theorem prefix4_10 : classify id fourteen 19 4 [3,1] 10 12 = true :=
by
  apply splitPrefix 18 4 [3,1] 10 12
  · exact prefix5_10
  · exact fun _ => prefix5_26

private theorem prefix3_2 : classify id fourteen 20 3 [1] 2 13 = true :=
by
  apply splitPrefix 19 3 [1] 2 13
  · exact prefix4_2
  · exact fun _ => prefix4_10

private theorem prefix8_6 : classify id fourteen 15 8 [2,1] 6 12 = true :=
by decide +kernel

private theorem prefix8_134 : classify id fourteen 15 8 [7,2,1] 134 11 = true :=
by decide +kernel

private theorem prefix7_6 : classify id fourteen 16 7 [2,1] 6 12 = true :=
by
  apply splitPrefix 15 7 [2,1] 6 12
  · exact prefix8_6
  · exact fun _ => prefix8_134

private theorem prefix8_70 : classify id fourteen 15 8 [6,2,1] 70 11 = true :=
by decide +kernel

private theorem prefix8_198 : classify id fourteen 15 8 [7,6,2,1] 198 10 = true :=
by decide +kernel

private theorem prefix7_70 : classify id fourteen 16 7 [6,2,1] 70 11 = true :=
by
  apply splitPrefix 15 7 [6,2,1] 70 11
  · exact prefix8_70
  · exact fun _ => prefix8_198

private theorem prefix6_6 : classify id fourteen 17 6 [2,1] 6 12 = true :=
by
  apply splitPrefix 16 6 [2,1] 6 12
  · exact prefix7_6
  · exact fun _ => prefix7_70

private theorem prefix8_38 : classify id fourteen 15 8 [5,2,1] 38 11 = true :=
by decide +kernel

private theorem prefix8_166 : classify id fourteen 15 8 [7,5,2,1] 166 10 = true :=
by decide +kernel

private theorem prefix7_38 : classify id fourteen 16 7 [5,2,1] 38 11 = true :=
by
  apply splitPrefix 15 7 [5,2,1] 38 11
  · exact prefix8_38
  · exact fun _ => prefix8_166

private theorem prefix8_102 : classify id fourteen 15 8 [6,5,2,1] 102 10 = true :=
by decide +kernel

private theorem prefix8_230 : classify id fourteen 15 8 [7,6,5,2,1] 230 9 = true :=
by decide +kernel

private theorem prefix7_102 : classify id fourteen 16 7 [6,5,2,1] 102 10 = true :=
by
  apply splitPrefix 15 7 [6,5,2,1] 102 10
  · exact prefix8_102
  · exact fun _ => prefix8_230

private theorem prefix6_38 : classify id fourteen 17 6 [5,2,1] 38 11 = true :=
by
  apply splitPrefix 16 6 [5,2,1] 38 11
  · exact prefix7_38
  · exact fun _ => prefix7_102

private theorem prefix5_6 : classify id fourteen 18 5 [2,1] 6 12 = true :=
by
  apply splitPrefix 17 5 [2,1] 6 12
  · exact prefix6_6
  · exact fun _ => prefix6_38

private theorem prefix8_22 : classify id fourteen 15 8 [4,2,1] 22 11 = true :=
by decide +kernel

private theorem prefix8_150 : classify id fourteen 15 8 [7,4,2,1] 150 10 = true :=
by decide +kernel

private theorem prefix7_22 : classify id fourteen 16 7 [4,2,1] 22 11 = true :=
by
  apply splitPrefix 15 7 [4,2,1] 22 11
  · exact prefix8_22
  · exact fun _ => prefix8_150

private theorem prefix8_86 : classify id fourteen 15 8 [6,4,2,1] 86 10 = true :=
by decide +kernel

private theorem prefix8_214 : classify id fourteen 15 8 [7,6,4,2,1] 214 9 = true :=
by decide +kernel

private theorem prefix7_86 : classify id fourteen 16 7 [6,4,2,1] 86 10 = true :=
by
  apply splitPrefix 15 7 [6,4,2,1] 86 10
  · exact prefix8_86
  · exact fun _ => prefix8_214

private theorem prefix6_22 : classify id fourteen 17 6 [4,2,1] 22 11 = true :=
by
  apply splitPrefix 16 6 [4,2,1] 22 11
  · exact prefix7_22
  · exact fun _ => prefix7_86

private theorem prefix8_54 : classify id fourteen 15 8 [5,4,2,1] 54 10 = true :=
by decide +kernel

private theorem prefix8_182 : classify id fourteen 15 8 [7,5,4,2,1] 182 9 = true :=
by decide +kernel

private theorem prefix7_54 : classify id fourteen 16 7 [5,4,2,1] 54 10 = true :=
by
  apply splitPrefix 15 7 [5,4,2,1] 54 10
  · exact prefix8_54
  · exact fun _ => prefix8_182

private theorem prefix8_118 : classify id fourteen 15 8 [6,5,4,2,1] 118 9 = true :=
by decide +kernel

private theorem prefix7_118 : classify id fourteen 16 7 [6,5,4,2,1] 118 9 = true :=
by
  apply splitPrefix 15 7 [6,5,4,2,1] 118 9
  · exact prefix8_118
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,4,2,1] 7 ≠ true) h)

private theorem prefix6_54 : classify id fourteen 17 6 [5,4,2,1] 54 10 = true :=
by
  apply splitPrefix 16 6 [5,4,2,1] 54 10
  · exact prefix7_54
  · exact fun _ => prefix7_118

private theorem prefix5_22 : classify id fourteen 18 5 [4,2,1] 22 11 = true :=
by
  apply splitPrefix 17 5 [4,2,1] 22 11
  · exact prefix6_22
  · exact fun _ => prefix6_54

private theorem prefix4_6 : classify id fourteen 19 4 [2,1] 6 12 = true :=
by
  apply splitPrefix 18 4 [2,1] 6 12
  · exact prefix5_6
  · exact fun _ => prefix5_22

private theorem prefix8_14 : classify id fourteen 15 8 [3,2,1] 14 11 = true :=
by decide +kernel

private theorem prefix8_142 : classify id fourteen 15 8 [7,3,2,1] 142 10 = true :=
by decide +kernel

private theorem prefix7_14 : classify id fourteen 16 7 [3,2,1] 14 11 = true :=
by
  apply splitPrefix 15 7 [3,2,1] 14 11
  · exact prefix8_14
  · exact fun _ => prefix8_142

private theorem prefix8_78 : classify id fourteen 15 8 [6,3,2,1] 78 10 = true :=
by decide +kernel

private theorem prefix8_206 : classify id fourteen 15 8 [7,6,3,2,1] 206 9 = true :=
by decide +kernel

private theorem prefix7_78 : classify id fourteen 16 7 [6,3,2,1] 78 10 = true :=
by
  apply splitPrefix 15 7 [6,3,2,1] 78 10
  · exact prefix8_78
  · exact fun _ => prefix8_206

private theorem prefix6_14 : classify id fourteen 17 6 [3,2,1] 14 11 = true :=
by
  apply splitPrefix 16 6 [3,2,1] 14 11
  · exact prefix7_14
  · exact fun _ => prefix7_78

private theorem prefix8_46 : classify id fourteen 15 8 [5,3,2,1] 46 10 = true :=
by decide +kernel

private theorem prefix7_46 : classify id fourteen 16 7 [5,3,2,1] 46 10 = true :=
by
  apply splitPrefix 15 7 [5,3,2,1] 46 10
  · exact prefix8_46
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,3,2,1] 7 ≠ true) h)

private theorem prefix8_110 : classify id fourteen 15 8 [6,5,3,2,1] 110 9 = true :=
by decide +kernel

private theorem prefix7_110 : classify id fourteen 16 7 [6,5,3,2,1] 110 9 = true :=
by
  apply splitPrefix 15 7 [6,5,3,2,1] 110 9
  · exact prefix8_110
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,3,2,1] 7 ≠ true) h)

private theorem prefix6_46 : classify id fourteen 17 6 [5,3,2,1] 46 10 = true :=
by
  apply splitPrefix 16 6 [5,3,2,1] 46 10
  · exact prefix7_46
  · exact fun _ => prefix7_110

private theorem prefix5_14 : classify id fourteen 18 5 [3,2,1] 14 11 = true :=
by
  apply splitPrefix 17 5 [3,2,1] 14 11
  · exact prefix6_14
  · exact fun _ => prefix6_46

private theorem prefix4_14 : classify id fourteen 19 4 [3,2,1] 14 11 = true :=
by
  apply splitPrefix 18 4 [3,2,1] 14 11
  · exact prefix5_14
  · intro h
    exact False.elim ((by decide +kernel : allowed [3,2,1] 4 ≠ true) h)

private theorem prefix3_6 : classify id fourteen 20 3 [2,1] 6 12 = true :=
by
  apply splitPrefix 19 3 [2,1] 6 12
  · exact prefix4_6
  · exact fun _ => prefix4_14

private theorem prefix2_2 : classify id fourteen 21 2 [1] 2 13 = true :=
by
  apply splitPrefix 20 2 [1] 2 13
  · exact prefix3_2
  · exact fun _ => prefix3_6

private theorem prefix1_0 : classify id fourteen 22 1 [] 0 14 = true :=
by
  apply splitPrefix 21 1 [] 0 14
  · exact prefix2_0
  · exact fun _ => prefix2_2

private theorem prefix8_1 : classify id fourteen 15 8 [0] 1 13 = true :=
by decide +kernel

private theorem prefix8_129 : classify id fourteen 15 8 [7,0] 129 12 = true :=
by decide +kernel

private theorem prefix7_1 : classify id fourteen 16 7 [0] 1 13 = true :=
by
  apply splitPrefix 15 7 [0] 1 13
  · exact prefix8_1
  · exact fun _ => prefix8_129

private theorem prefix8_65 : classify id fourteen 15 8 [6,0] 65 12 = true :=
by decide +kernel

private theorem prefix8_193 : classify id fourteen 15 8 [7,6,0] 193 11 = true :=
by decide +kernel

private theorem prefix7_65 : classify id fourteen 16 7 [6,0] 65 12 = true :=
by
  apply splitPrefix 15 7 [6,0] 65 12
  · exact prefix8_65
  · exact fun _ => prefix8_193

private theorem prefix6_1 : classify id fourteen 17 6 [0] 1 13 = true :=
by
  apply splitPrefix 16 6 [0] 1 13
  · exact prefix7_1
  · exact fun _ => prefix7_65

private theorem prefix8_33 : classify id fourteen 15 8 [5,0] 33 12 = true :=
by decide +kernel

private theorem prefix8_161 : classify id fourteen 15 8 [7,5,0] 161 11 = true :=
by decide +kernel

private theorem prefix7_33 : classify id fourteen 16 7 [5,0] 33 12 = true :=
by
  apply splitPrefix 15 7 [5,0] 33 12
  · exact prefix8_33
  · exact fun _ => prefix8_161

private theorem prefix8_97 : classify id fourteen 15 8 [6,5,0] 97 11 = true :=
by decide +kernel

private theorem prefix8_225 : classify id fourteen 15 8 [7,6,5,0] 225 10 = true :=
by decide +kernel

private theorem prefix7_97 : classify id fourteen 16 7 [6,5,0] 97 11 = true :=
by
  apply splitPrefix 15 7 [6,5,0] 97 11
  · exact prefix8_97
  · exact fun _ => prefix8_225

private theorem prefix6_33 : classify id fourteen 17 6 [5,0] 33 12 = true :=
by
  apply splitPrefix 16 6 [5,0] 33 12
  · exact prefix7_33
  · exact fun _ => prefix7_97

private theorem prefix5_1 : classify id fourteen 18 5 [0] 1 13 = true :=
by
  apply splitPrefix 17 5 [0] 1 13
  · exact prefix6_1
  · exact fun _ => prefix6_33

private theorem prefix8_17 : classify id fourteen 15 8 [4,0] 17 12 = true :=
by decide +kernel

private theorem prefix8_145 : classify id fourteen 15 8 [7,4,0] 145 11 = true :=
by decide +kernel

private theorem prefix7_17 : classify id fourteen 16 7 [4,0] 17 12 = true :=
by
  apply splitPrefix 15 7 [4,0] 17 12
  · exact prefix8_17
  · exact fun _ => prefix8_145

private theorem prefix8_81 : classify id fourteen 15 8 [6,4,0] 81 11 = true :=
by decide +kernel

private theorem prefix8_209 : classify id fourteen 15 8 [7,6,4,0] 209 10 = true :=
by decide +kernel

private theorem prefix7_81 : classify id fourteen 16 7 [6,4,0] 81 11 = true :=
by
  apply splitPrefix 15 7 [6,4,0] 81 11
  · exact prefix8_81
  · exact fun _ => prefix8_209

private theorem prefix6_17 : classify id fourteen 17 6 [4,0] 17 12 = true :=
by
  apply splitPrefix 16 6 [4,0] 17 12
  · exact prefix7_17
  · exact fun _ => prefix7_81

private theorem prefix8_49 : classify id fourteen 15 8 [5,4,0] 49 11 = true :=
by decide +kernel

private theorem prefix8_177 : classify id fourteen 15 8 [7,5,4,0] 177 10 = true :=
by decide +kernel

private theorem prefix7_49 : classify id fourteen 16 7 [5,4,0] 49 11 = true :=
by
  apply splitPrefix 15 7 [5,4,0] 49 11
  · exact prefix8_49
  · exact fun _ => prefix8_177

private theorem prefix8_113 : classify id fourteen 15 8 [6,5,4,0] 113 10 = true :=
by decide +kernel

private theorem prefix7_113 : classify id fourteen 16 7 [6,5,4,0] 113 10 = true :=
by
  apply splitPrefix 15 7 [6,5,4,0] 113 10
  · exact prefix8_113
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,4,0] 7 ≠ true) h)

private theorem prefix6_49 : classify id fourteen 17 6 [5,4,0] 49 11 = true :=
by
  apply splitPrefix 16 6 [5,4,0] 49 11
  · exact prefix7_49
  · exact fun _ => prefix7_113

private theorem prefix5_17 : classify id fourteen 18 5 [4,0] 17 12 = true :=
by
  apply splitPrefix 17 5 [4,0] 17 12
  · exact prefix6_17
  · exact fun _ => prefix6_49

private theorem prefix4_1 : classify id fourteen 19 4 [0] 1 13 = true :=
by
  apply splitPrefix 18 4 [0] 1 13
  · exact prefix5_1
  · exact fun _ => prefix5_17

private theorem prefix8_9 : classify id fourteen 15 8 [3,0] 9 12 = true :=
by decide +kernel

private theorem prefix8_137 : classify id fourteen 15 8 [7,3,0] 137 11 = true :=
by decide +kernel

private theorem prefix7_9 : classify id fourteen 16 7 [3,0] 9 12 = true :=
by
  apply splitPrefix 15 7 [3,0] 9 12
  · exact prefix8_9
  · exact fun _ => prefix8_137

private theorem prefix8_73 : classify id fourteen 15 8 [6,3,0] 73 11 = true :=
by decide +kernel

private theorem prefix8_201 : classify id fourteen 15 8 [7,6,3,0] 201 10 = true :=
by decide +kernel

private theorem prefix7_73 : classify id fourteen 16 7 [6,3,0] 73 11 = true :=
by
  apply splitPrefix 15 7 [6,3,0] 73 11
  · exact prefix8_73
  · exact fun _ => prefix8_201

private theorem prefix6_9 : classify id fourteen 17 6 [3,0] 9 12 = true :=
by
  apply splitPrefix 16 6 [3,0] 9 12
  · exact prefix7_9
  · exact fun _ => prefix7_73

private theorem prefix8_41 : classify id fourteen 15 8 [5,3,0] 41 11 = true :=
by decide +kernel

private theorem prefix8_169 : classify id fourteen 15 8 [7,5,3,0] 169 10 = true :=
by decide +kernel

private theorem prefix7_41 : classify id fourteen 16 7 [5,3,0] 41 11 = true :=
by
  apply splitPrefix 15 7 [5,3,0] 41 11
  · exact prefix8_41
  · exact fun _ => prefix8_169

private theorem prefix8_105 : classify id fourteen 15 8 [6,5,3,0] 105 10 = true :=
by decide +kernel

private theorem prefix8_233 : classify id fourteen 15 8 [7,6,5,3,0] 233 9 = true :=
by decide +kernel

private theorem prefix7_105 : classify id fourteen 16 7 [6,5,3,0] 105 10 = true :=
by
  apply splitPrefix 15 7 [6,5,3,0] 105 10
  · exact prefix8_105
  · exact fun _ => prefix8_233

private theorem prefix6_41 : classify id fourteen 17 6 [5,3,0] 41 11 = true :=
by
  apply splitPrefix 16 6 [5,3,0] 41 11
  · exact prefix7_41
  · exact fun _ => prefix7_105

private theorem prefix5_9 : classify id fourteen 18 5 [3,0] 9 12 = true :=
by
  apply splitPrefix 17 5 [3,0] 9 12
  · exact prefix6_9
  · exact fun _ => prefix6_41

private theorem prefix8_25 : classify id fourteen 15 8 [4,3,0] 25 11 = true :=
by decide +kernel

private theorem prefix8_153 : classify id fourteen 15 8 [7,4,3,0] 153 10 = true :=
by decide +kernel

private theorem prefix7_25 : classify id fourteen 16 7 [4,3,0] 25 11 = true :=
by
  apply splitPrefix 15 7 [4,3,0] 25 11
  · exact prefix8_25
  · exact fun _ => prefix8_153

private theorem prefix8_89 : classify id fourteen 15 8 [6,4,3,0] 89 10 = true :=
by decide +kernel

private theorem prefix8_217 : classify id fourteen 15 8 [7,6,4,3,0] 217 9 = true :=
by decide +kernel

private theorem prefix7_89 : classify id fourteen 16 7 [6,4,3,0] 89 10 = true :=
by
  apply splitPrefix 15 7 [6,4,3,0] 89 10
  · exact prefix8_89
  · exact fun _ => prefix8_217

private theorem prefix6_25 : classify id fourteen 17 6 [4,3,0] 25 11 = true :=
by
  apply splitPrefix 16 6 [4,3,0] 25 11
  · exact prefix7_25
  · exact fun _ => prefix7_89

private theorem prefix8_57 : classify id fourteen 15 8 [5,4,3,0] 57 10 = true :=
by decide +kernel

private theorem prefix8_185 : classify id fourteen 15 8 [7,5,4,3,0] 185 9 = true :=
by decide +kernel

private theorem prefix7_57 : classify id fourteen 16 7 [5,4,3,0] 57 10 = true :=
by
  apply splitPrefix 15 7 [5,4,3,0] 57 10
  · exact prefix8_57
  · exact fun _ => prefix8_185

private theorem prefix6_57 : classify id fourteen 17 6 [5,4,3,0] 57 10 = true :=
by
  apply splitPrefix 16 6 [5,4,3,0] 57 10
  · exact prefix7_57
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,3,0] 6 ≠ true) h)

private theorem prefix5_25 : classify id fourteen 18 5 [4,3,0] 25 11 = true :=
by
  apply splitPrefix 17 5 [4,3,0] 25 11
  · exact prefix6_25
  · exact fun _ => prefix6_57

private theorem prefix4_9 : classify id fourteen 19 4 [3,0] 9 12 = true :=
by
  apply splitPrefix 18 4 [3,0] 9 12
  · exact prefix5_9
  · exact fun _ => prefix5_25

private theorem prefix3_1 : classify id fourteen 20 3 [0] 1 13 = true :=
by
  apply splitPrefix 19 3 [0] 1 13
  · exact prefix4_1
  · exact fun _ => prefix4_9

private theorem prefix8_5 : classify id fourteen 15 8 [2,0] 5 12 = true :=
by decide +kernel

private theorem prefix8_133 : classify id fourteen 15 8 [7,2,0] 133 11 = true :=
by decide +kernel

private theorem prefix7_5 : classify id fourteen 16 7 [2,0] 5 12 = true :=
by
  apply splitPrefix 15 7 [2,0] 5 12
  · exact prefix8_5
  · exact fun _ => prefix8_133

private theorem prefix8_69 : classify id fourteen 15 8 [6,2,0] 69 11 = true :=
by decide +kernel

private theorem prefix8_197 : classify id fourteen 15 8 [7,6,2,0] 197 10 = true :=
by decide +kernel

private theorem prefix7_69 : classify id fourteen 16 7 [6,2,0] 69 11 = true :=
by
  apply splitPrefix 15 7 [6,2,0] 69 11
  · exact prefix8_69
  · exact fun _ => prefix8_197

private theorem prefix6_5 : classify id fourteen 17 6 [2,0] 5 12 = true :=
by
  apply splitPrefix 16 6 [2,0] 5 12
  · exact prefix7_5
  · exact fun _ => prefix7_69

private theorem prefix8_37 : classify id fourteen 15 8 [5,2,0] 37 11 = true :=
by decide +kernel

private theorem prefix8_165 : classify id fourteen 15 8 [7,5,2,0] 165 10 = true :=
by decide +kernel

private theorem prefix7_37 : classify id fourteen 16 7 [5,2,0] 37 11 = true :=
by
  apply splitPrefix 15 7 [5,2,0] 37 11
  · exact prefix8_37
  · exact fun _ => prefix8_165

private theorem prefix8_101 : classify id fourteen 15 8 [6,5,2,0] 101 10 = true :=
by decide +kernel

private theorem prefix8_229 : classify id fourteen 15 8 [7,6,5,2,0] 229 9 = true :=
by decide +kernel

private theorem prefix7_101 : classify id fourteen 16 7 [6,5,2,0] 101 10 = true :=
by
  apply splitPrefix 15 7 [6,5,2,0] 101 10
  · exact prefix8_101
  · exact fun _ => prefix8_229

private theorem prefix6_37 : classify id fourteen 17 6 [5,2,0] 37 11 = true :=
by
  apply splitPrefix 16 6 [5,2,0] 37 11
  · exact prefix7_37
  · exact fun _ => prefix7_101

private theorem prefix5_5 : classify id fourteen 18 5 [2,0] 5 12 = true :=
by
  apply splitPrefix 17 5 [2,0] 5 12
  · exact prefix6_5
  · exact fun _ => prefix6_37

private theorem prefix8_21 : classify id fourteen 15 8 [4,2,0] 21 11 = true :=
by decide +kernel

private theorem prefix8_149 : classify id fourteen 15 8 [7,4,2,0] 149 10 = true :=
by decide +kernel

private theorem prefix7_21 : classify id fourteen 16 7 [4,2,0] 21 11 = true :=
by
  apply splitPrefix 15 7 [4,2,0] 21 11
  · exact prefix8_21
  · exact fun _ => prefix8_149

private theorem prefix6_21 : classify id fourteen 17 6 [4,2,0] 21 11 = true :=
by
  apply splitPrefix 16 6 [4,2,0] 21 11
  · exact prefix7_21
  · intro h
    exact False.elim ((by decide +kernel : allowed [4,2,0] 6 ≠ true) h)

private theorem prefix8_53 : classify id fourteen 15 8 [5,4,2,0] 53 10 = true :=
by decide +kernel

private theorem prefix8_181 : classify id fourteen 15 8 [7,5,4,2,0] 181 9 = true :=
by decide +kernel

private theorem prefix7_53 : classify id fourteen 16 7 [5,4,2,0] 53 10 = true :=
by
  apply splitPrefix 15 7 [5,4,2,0] 53 10
  · exact prefix8_53
  · exact fun _ => prefix8_181

private theorem prefix6_53 : classify id fourteen 17 6 [5,4,2,0] 53 10 = true :=
by
  apply splitPrefix 16 6 [5,4,2,0] 53 10
  · exact prefix7_53
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,2,0] 6 ≠ true) h)

private theorem prefix5_21 : classify id fourteen 18 5 [4,2,0] 21 11 = true :=
by
  apply splitPrefix 17 5 [4,2,0] 21 11
  · exact prefix6_21
  · exact fun _ => prefix6_53

private theorem prefix4_5 : classify id fourteen 19 4 [2,0] 5 12 = true :=
by
  apply splitPrefix 18 4 [2,0] 5 12
  · exact prefix5_5
  · exact fun _ => prefix5_21

private theorem prefix8_13 : classify id fourteen 15 8 [3,2,0] 13 11 = true :=
by decide +kernel

private theorem prefix8_141 : classify id fourteen 15 8 [7,3,2,0] 141 10 = true :=
by decide +kernel

private theorem prefix7_13 : classify id fourteen 16 7 [3,2,0] 13 11 = true :=
by
  apply splitPrefix 15 7 [3,2,0] 13 11
  · exact prefix8_13
  · exact fun _ => prefix8_141

private theorem prefix8_77 : classify id fourteen 15 8 [6,3,2,0] 77 10 = true :=
by decide +kernel

private theorem prefix8_205 : classify id fourteen 15 8 [7,6,3,2,0] 205 9 = true :=
by decide +kernel

private theorem prefix7_77 : classify id fourteen 16 7 [6,3,2,0] 77 10 = true :=
by
  apply splitPrefix 15 7 [6,3,2,0] 77 10
  · exact prefix8_77
  · exact fun _ => prefix8_205

private theorem prefix6_13 : classify id fourteen 17 6 [3,2,0] 13 11 = true :=
by
  apply splitPrefix 16 6 [3,2,0] 13 11
  · exact prefix7_13
  · exact fun _ => prefix7_77

private theorem prefix8_45 : classify id fourteen 15 8 [5,3,2,0] 45 10 = true :=
by decide +kernel

private theorem prefix8_173 : classify id fourteen 15 8 [7,5,3,2,0] 173 9 = true :=
by decide +kernel

private theorem prefix7_45 : classify id fourteen 16 7 [5,3,2,0] 45 10 = true :=
by
  apply splitPrefix 15 7 [5,3,2,0] 45 10
  · exact prefix8_45
  · exact fun _ => prefix8_173

private theorem prefix8_109 : classify id fourteen 15 8 [6,5,3,2,0] 109 9 = true :=
by decide +kernel

private theorem prefix8_237 : classify id fourteen 15 8 [7,6,5,3,2,0] 237 8 = true :=
by decide +kernel

private theorem prefix7_109 : classify id fourteen 16 7 [6,5,3,2,0] 109 9 = true :=
by
  apply splitPrefix 15 7 [6,5,3,2,0] 109 9
  · exact prefix8_109
  · exact fun _ => prefix8_237

private theorem prefix6_45 : classify id fourteen 17 6 [5,3,2,0] 45 10 = true :=
by
  apply splitPrefix 16 6 [5,3,2,0] 45 10
  · exact prefix7_45
  · exact fun _ => prefix7_109

private theorem prefix5_13 : classify id fourteen 18 5 [3,2,0] 13 11 = true :=
by
  apply splitPrefix 17 5 [3,2,0] 13 11
  · exact prefix6_13
  · exact fun _ => prefix6_45

private theorem prefix8_29 : classify id fourteen 15 8 [4,3,2,0] 29 10 = true :=
by decide +kernel

private theorem prefix8_157 : classify id fourteen 15 8 [7,4,3,2,0] 157 9 = true :=
by decide +kernel

private theorem prefix7_29 : classify id fourteen 16 7 [4,3,2,0] 29 10 = true :=
by
  apply splitPrefix 15 7 [4,3,2,0] 29 10
  · exact prefix8_29
  · exact fun _ => prefix8_157

private theorem prefix6_29 : classify id fourteen 17 6 [4,3,2,0] 29 10 = true :=
by
  apply splitPrefix 16 6 [4,3,2,0] 29 10
  · exact prefix7_29
  · intro h
    exact False.elim ((by decide +kernel : allowed [4,3,2,0] 6 ≠ true) h)

private theorem prefix5_29 : classify id fourteen 18 5 [4,3,2,0] 29 10 = true :=
by
  apply splitPrefix 17 5 [4,3,2,0] 29 10
  · exact prefix6_29
  · intro h
    exact False.elim ((by decide +kernel : allowed [4,3,2,0] 5 ≠ true) h)

private theorem prefix4_13 : classify id fourteen 19 4 [3,2,0] 13 11 = true :=
by
  apply splitPrefix 18 4 [3,2,0] 13 11
  · exact prefix5_13
  · exact fun _ => prefix5_29

private theorem prefix3_5 : classify id fourteen 20 3 [2,0] 5 12 = true :=
by
  apply splitPrefix 19 3 [2,0] 5 12
  · exact prefix4_5
  · exact fun _ => prefix4_13

private theorem prefix2_1 : classify id fourteen 21 2 [0] 1 13 = true :=
by
  apply splitPrefix 20 2 [0] 1 13
  · exact prefix3_1
  · exact fun _ => prefix3_5

private theorem prefix8_3 : classify id fourteen 15 8 [1,0] 3 12 = true :=
by decide +kernel

private theorem prefix8_131 : classify id fourteen 15 8 [7,1,0] 131 11 = true :=
by decide +kernel

private theorem prefix7_3 : classify id fourteen 16 7 [1,0] 3 12 = true :=
by
  apply splitPrefix 15 7 [1,0] 3 12
  · exact prefix8_3
  · exact fun _ => prefix8_131

private theorem prefix8_67 : classify id fourteen 15 8 [6,1,0] 67 11 = true :=
by decide +kernel

private theorem prefix8_195 : classify id fourteen 15 8 [7,6,1,0] 195 10 = true :=
by decide +kernel

private theorem prefix7_67 : classify id fourteen 16 7 [6,1,0] 67 11 = true :=
by
  apply splitPrefix 15 7 [6,1,0] 67 11
  · exact prefix8_67
  · exact fun _ => prefix8_195

private theorem prefix6_3 : classify id fourteen 17 6 [1,0] 3 12 = true :=
by
  apply splitPrefix 16 6 [1,0] 3 12
  · exact prefix7_3
  · exact fun _ => prefix7_67

private theorem prefix8_35 : classify id fourteen 15 8 [5,1,0] 35 11 = true :=
by decide +kernel

private theorem prefix8_163 : classify id fourteen 15 8 [7,5,1,0] 163 10 = true :=
by decide +kernel

private theorem prefix7_35 : classify id fourteen 16 7 [5,1,0] 35 11 = true :=
by
  apply splitPrefix 15 7 [5,1,0] 35 11
  · exact prefix8_35
  · exact fun _ => prefix8_163

private theorem prefix8_99 : classify id fourteen 15 8 [6,5,1,0] 99 10 = true :=
by decide +kernel

private theorem prefix8_227 : classify id fourteen 15 8 [7,6,5,1,0] 227 9 = true :=
by decide +kernel

private theorem prefix7_99 : classify id fourteen 16 7 [6,5,1,0] 99 10 = true :=
by
  apply splitPrefix 15 7 [6,5,1,0] 99 10
  · exact prefix8_99
  · exact fun _ => prefix8_227

private theorem prefix6_35 : classify id fourteen 17 6 [5,1,0] 35 11 = true :=
by
  apply splitPrefix 16 6 [5,1,0] 35 11
  · exact prefix7_35
  · exact fun _ => prefix7_99

private theorem prefix5_3 : classify id fourteen 18 5 [1,0] 3 12 = true :=
by
  apply splitPrefix 17 5 [1,0] 3 12
  · exact prefix6_3
  · exact fun _ => prefix6_35

private theorem prefix8_19 : classify id fourteen 15 8 [4,1,0] 19 11 = true :=
by decide +kernel

private theorem prefix8_147 : classify id fourteen 15 8 [7,4,1,0] 147 10 = true :=
by decide +kernel

private theorem prefix7_19 : classify id fourteen 16 7 [4,1,0] 19 11 = true :=
by
  apply splitPrefix 15 7 [4,1,0] 19 11
  · exact prefix8_19
  · exact fun _ => prefix8_147

private theorem prefix8_83 : classify id fourteen 15 8 [6,4,1,0] 83 10 = true :=
by decide +kernel

private theorem prefix8_211 : classify id fourteen 15 8 [7,6,4,1,0] 211 9 = true :=
by decide +kernel

private theorem prefix7_83 : classify id fourteen 16 7 [6,4,1,0] 83 10 = true :=
by
  apply splitPrefix 15 7 [6,4,1,0] 83 10
  · exact prefix8_83
  · exact fun _ => prefix8_211

private theorem prefix6_19 : classify id fourteen 17 6 [4,1,0] 19 11 = true :=
by
  apply splitPrefix 16 6 [4,1,0] 19 11
  · exact prefix7_19
  · exact fun _ => prefix7_83

private theorem prefix8_51 : classify id fourteen 15 8 [5,4,1,0] 51 10 = true :=
by decide +kernel

private theorem prefix8_179 : classify id fourteen 15 8 [7,5,4,1,0] 179 9 = true :=
by decide +kernel

private theorem prefix7_51 : classify id fourteen 16 7 [5,4,1,0] 51 10 = true :=
by
  apply splitPrefix 15 7 [5,4,1,0] 51 10
  · exact prefix8_51
  · exact fun _ => prefix8_179

private theorem prefix8_115 : classify id fourteen 15 8 [6,5,4,1,0] 115 9 = true :=
by decide +kernel

private theorem prefix7_115 : classify id fourteen 16 7 [6,5,4,1,0] 115 9 = true :=
by
  apply splitPrefix 15 7 [6,5,4,1,0] 115 9
  · exact prefix8_115
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,4,1,0] 7 ≠ true) h)

private theorem prefix6_51 : classify id fourteen 17 6 [5,4,1,0] 51 10 = true :=
by
  apply splitPrefix 16 6 [5,4,1,0] 51 10
  · exact prefix7_51
  · exact fun _ => prefix7_115

private theorem prefix5_19 : classify id fourteen 18 5 [4,1,0] 19 11 = true :=
by
  apply splitPrefix 17 5 [4,1,0] 19 11
  · exact prefix6_19
  · exact fun _ => prefix6_51

private theorem prefix4_3 : classify id fourteen 19 4 [1,0] 3 12 = true :=
by
  apply splitPrefix 18 4 [1,0] 3 12
  · exact prefix5_3
  · exact fun _ => prefix5_19

private theorem prefix8_11 : classify id fourteen 15 8 [3,1,0] 11 11 = true :=
by decide +kernel

private theorem prefix8_139 : classify id fourteen 15 8 [7,3,1,0] 139 10 = true :=
by decide +kernel

private theorem prefix7_11 : classify id fourteen 16 7 [3,1,0] 11 11 = true :=
by
  apply splitPrefix 15 7 [3,1,0] 11 11
  · exact prefix8_11
  · exact fun _ => prefix8_139

private theorem prefix8_75 : classify id fourteen 15 8 [6,3,1,0] 75 10 = true :=
by decide +kernel

private theorem prefix8_203 : classify id fourteen 15 8 [7,6,3,1,0] 203 9 = true :=
by decide +kernel

private theorem prefix7_75 : classify id fourteen 16 7 [6,3,1,0] 75 10 = true :=
by
  apply splitPrefix 15 7 [6,3,1,0] 75 10
  · exact prefix8_75
  · exact fun _ => prefix8_203

private theorem prefix6_11 : classify id fourteen 17 6 [3,1,0] 11 11 = true :=
by
  apply splitPrefix 16 6 [3,1,0] 11 11
  · exact prefix7_11
  · exact fun _ => prefix7_75

private theorem prefix8_43 : classify id fourteen 15 8 [5,3,1,0] 43 10 = true :=
by decide +kernel

private theorem prefix7_43 : classify id fourteen 16 7 [5,3,1,0] 43 10 = true :=
by
  apply splitPrefix 15 7 [5,3,1,0] 43 10
  · exact prefix8_43
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,3,1,0] 7 ≠ true) h)

private theorem prefix8_107 : classify id fourteen 15 8 [6,5,3,1,0] 107 9 = true :=
by decide +kernel

private theorem prefix7_107 : classify id fourteen 16 7 [6,5,3,1,0] 107 9 = true :=
by
  apply splitPrefix 15 7 [6,5,3,1,0] 107 9
  · exact prefix8_107
  · intro h
    exact False.elim ((by decide +kernel : allowed [6,5,3,1,0] 7 ≠ true) h)

private theorem prefix6_43 : classify id fourteen 17 6 [5,3,1,0] 43 10 = true :=
by
  apply splitPrefix 16 6 [5,3,1,0] 43 10
  · exact prefix7_43
  · exact fun _ => prefix7_107

private theorem prefix5_11 : classify id fourteen 18 5 [3,1,0] 11 11 = true :=
by
  apply splitPrefix 17 5 [3,1,0] 11 11
  · exact prefix6_11
  · exact fun _ => prefix6_43

private theorem prefix8_27 : classify id fourteen 15 8 [4,3,1,0] 27 10 = true :=
by decide +kernel

private theorem prefix8_155 : classify id fourteen 15 8 [7,4,3,1,0] 155 9 = true :=
by decide +kernel

private theorem prefix7_27 : classify id fourteen 16 7 [4,3,1,0] 27 10 = true :=
by
  apply splitPrefix 15 7 [4,3,1,0] 27 10
  · exact prefix8_27
  · exact fun _ => prefix8_155

private theorem prefix8_91 : classify id fourteen 15 8 [6,4,3,1,0] 91 9 = true :=
by decide +kernel

private theorem prefix8_219 : classify id fourteen 15 8 [7,6,4,3,1,0] 219 8 = true :=
by decide +kernel

private theorem prefix7_91 : classify id fourteen 16 7 [6,4,3,1,0] 91 9 = true :=
by
  apply splitPrefix 15 7 [6,4,3,1,0] 91 9
  · exact prefix8_91
  · exact fun _ => prefix8_219

private theorem prefix6_27 : classify id fourteen 17 6 [4,3,1,0] 27 10 = true :=
by
  apply splitPrefix 16 6 [4,3,1,0] 27 10
  · exact prefix7_27
  · exact fun _ => prefix7_91

private theorem prefix8_59 : classify id fourteen 15 8 [5,4,3,1,0] 59 9 = true :=
by decide +kernel

private theorem prefix7_59 : classify id fourteen 16 7 [5,4,3,1,0] 59 9 = true :=
by
  apply splitPrefix 15 7 [5,4,3,1,0] 59 9
  · exact prefix8_59
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,3,1,0] 7 ≠ true) h)

private theorem prefix6_59 : classify id fourteen 17 6 [5,4,3,1,0] 59 9 = true :=
by
  apply splitPrefix 16 6 [5,4,3,1,0] 59 9
  · exact prefix7_59
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,3,1,0] 6 ≠ true) h)

private theorem prefix5_27 : classify id fourteen 18 5 [4,3,1,0] 27 10 = true :=
by
  apply splitPrefix 17 5 [4,3,1,0] 27 10
  · exact prefix6_27
  · exact fun _ => prefix6_59

private theorem prefix4_11 : classify id fourteen 19 4 [3,1,0] 11 11 = true :=
by
  apply splitPrefix 18 4 [3,1,0] 11 11
  · exact prefix5_11
  · exact fun _ => prefix5_27

private theorem prefix3_3 : classify id fourteen 20 3 [1,0] 3 12 = true :=
by
  apply splitPrefix 19 3 [1,0] 3 12
  · exact prefix4_3
  · exact fun _ => prefix4_11

private theorem prefix8_7 : classify id fourteen 15 8 [2,1,0] 7 11 = true :=
by decide +kernel

private theorem prefix8_135 : classify id fourteen 15 8 [7,2,1,0] 135 10 = true :=
by decide +kernel

private theorem prefix7_7 : classify id fourteen 16 7 [2,1,0] 7 11 = true :=
by
  apply splitPrefix 15 7 [2,1,0] 7 11
  · exact prefix8_7
  · exact fun _ => prefix8_135

private theorem prefix8_71 : classify id fourteen 15 8 [6,2,1,0] 71 10 = true :=
by decide +kernel

private theorem prefix8_199 : classify id fourteen 15 8 [7,6,2,1,0] 199 9 = true :=
by decide +kernel

private theorem prefix7_71 : classify id fourteen 16 7 [6,2,1,0] 71 10 = true :=
by
  apply splitPrefix 15 7 [6,2,1,0] 71 10
  · exact prefix8_71
  · exact fun _ => prefix8_199

private theorem prefix6_7 : classify id fourteen 17 6 [2,1,0] 7 11 = true :=
by
  apply splitPrefix 16 6 [2,1,0] 7 11
  · exact prefix7_7
  · exact fun _ => prefix7_71

private theorem prefix8_39 : classify id fourteen 15 8 [5,2,1,0] 39 10 = true :=
by decide +kernel

private theorem prefix8_167 : classify id fourteen 15 8 [7,5,2,1,0] 167 9 = true :=
by decide +kernel

private theorem prefix7_39 : classify id fourteen 16 7 [5,2,1,0] 39 10 = true :=
by
  apply splitPrefix 15 7 [5,2,1,0] 39 10
  · exact prefix8_39
  · exact fun _ => prefix8_167

private theorem prefix8_103 : classify id fourteen 15 8 [6,5,2,1,0] 103 9 = true :=
by decide +kernel

private theorem prefix8_231 : classify id fourteen 15 8 [7,6,5,2,1,0] 231 8 = true :=
by decide +kernel

private theorem prefix7_103 : classify id fourteen 16 7 [6,5,2,1,0] 103 9 = true :=
by
  apply splitPrefix 15 7 [6,5,2,1,0] 103 9
  · exact prefix8_103
  · exact fun _ => prefix8_231

private theorem prefix6_39 : classify id fourteen 17 6 [5,2,1,0] 39 10 = true :=
by
  apply splitPrefix 16 6 [5,2,1,0] 39 10
  · exact prefix7_39
  · exact fun _ => prefix7_103

private theorem prefix5_7 : classify id fourteen 18 5 [2,1,0] 7 11 = true :=
by
  apply splitPrefix 17 5 [2,1,0] 7 11
  · exact prefix6_7
  · exact fun _ => prefix6_39

private theorem prefix8_23 : classify id fourteen 15 8 [4,2,1,0] 23 10 = true :=
by decide +kernel

private theorem prefix8_151 : classify id fourteen 15 8 [7,4,2,1,0] 151 9 = true :=
by decide +kernel

private theorem prefix7_23 : classify id fourteen 16 7 [4,2,1,0] 23 10 = true :=
by
  apply splitPrefix 15 7 [4,2,1,0] 23 10
  · exact prefix8_23
  · exact fun _ => prefix8_151

private theorem prefix6_23 : classify id fourteen 17 6 [4,2,1,0] 23 10 = true :=
by
  apply splitPrefix 16 6 [4,2,1,0] 23 10
  · exact prefix7_23
  · intro h
    exact False.elim ((by decide +kernel : allowed [4,2,1,0] 6 ≠ true) h)

private theorem prefix8_55 : classify id fourteen 15 8 [5,4,2,1,0] 55 9 = true :=
by decide +kernel

private theorem prefix8_183 : classify id fourteen 15 8 [7,5,4,2,1,0] 183 8 = true :=
by decide +kernel

private theorem prefix7_55 : classify id fourteen 16 7 [5,4,2,1,0] 55 9 = true :=
by
  apply splitPrefix 15 7 [5,4,2,1,0] 55 9
  · exact prefix8_55
  · exact fun _ => prefix8_183

private theorem prefix6_55 : classify id fourteen 17 6 [5,4,2,1,0] 55 9 = true :=
by
  apply splitPrefix 16 6 [5,4,2,1,0] 55 9
  · exact prefix7_55
  · intro h
    exact False.elim ((by decide +kernel : allowed [5,4,2,1,0] 6 ≠ true) h)

private theorem prefix5_23 : classify id fourteen 18 5 [4,2,1,0] 23 10 = true :=
by
  apply splitPrefix 17 5 [4,2,1,0] 23 10
  · exact prefix6_23
  · exact fun _ => prefix6_55

private theorem prefix4_7 : classify id fourteen 19 4 [2,1,0] 7 11 = true :=
by
  apply splitPrefix 18 4 [2,1,0] 7 11
  · exact prefix5_7
  · exact fun _ => prefix5_23

private theorem prefix3_7 : classify id fourteen 20 3 [2,1,0] 7 11 = true :=
by
  apply splitPrefix 19 3 [2,1,0] 7 11
  · exact prefix4_7
  · intro h
    exact False.elim ((by decide +kernel : allowed [2,1,0] 3 ≠ true) h)

private theorem prefix2_3 : classify id fourteen 21 2 [1,0] 3 12 = true :=
by
  apply splitPrefix 20 2 [1,0] 3 12
  · exact prefix3_3
  · exact fun _ => prefix3_7

private theorem prefix1_1 : classify id fourteen 22 1 [0] 1 13 = true :=
by
  apply splitPrefix 21 1 [0] 1 13
  · exact prefix2_1
  · exact fun _ => prefix2_3

private theorem prefix0_0 : classify id fourteen 23 0 [] 0 14 = true :=
by
  apply splitPrefix 22 0 [] 0 14
  · exact prefix1_0
  · exact fun _ => prefix1_1

private theorem table_covers : classify id fourteen 23 0 [] 0 14 = true := prefix0_0
private theorem table_counts : fourteen.all (fun w => decide (count w.testBit 0 23 = 14)) = true := by decide +kernel

theorem fourteen_weight {w : Nat} (member : w ∈ fourteen) : count w.testBit 0 23 = 14 :=
  of_decide_eq_true (List.all_eq_true.mp table_counts w member)

theorem fourteen_covers {t : Nat → Bool} (free : Free t 23) (big : 14 ≤ count t 0 23) :
    mask t 0 23 ∈ fourteen := by
  have h := classify_sound (caps := id) free (fun a n _ => count_le_length t a n)
    23 0 [] 0 14 (by decide) (by simp) big table_covers
  simpa only [Nat.pow_zero,Nat.one_mul,Nat.zero_add] using h

#print axioms fourteen_covers
#print axioms fourteen_weight
end FourTermInterval.OuterTwenty
