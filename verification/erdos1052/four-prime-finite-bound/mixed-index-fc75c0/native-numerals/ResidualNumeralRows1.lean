import ResidualNumeralRules

namespace ResidualNumerals

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem cert_131 :
    269665073 ∣ 4 ^ 131 + 1 ∧
    269665073 % 3 = 2 ∧
    Nat.gcd 269665073 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 131 269665073 2 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_139 :
    557 ∣ 4 ^ 139 + 1 ∧
    557 % 3 = 2 ∧
    Nat.gcd 557 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 139 557 2 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_163 :
    653 ∣ 4 ^ 163 + 1 ∧
    653 % 3 = 2 ∧
    Nat.gcd 653 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 163 653 2 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_179 :
    31815461 ∣ 4 ^ 179 + 1 ∧
    31815461 % 3 = 2 ∧
    Nat.gcd 31815461 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 179 31815461 2 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_211 :
    95110361 ∣ 4 ^ 211 + 1 ∧
    95110361 % 3 = 2 ∧
    Nat.gcd 95110361 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 211 95110361 2 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_227 :
    83132849 ∣ 4 ^ 227 + 1 ∧
    83132849 % 3 = 2 ∧
    Nat.gcd 83132849 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 227 83132849 2 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_251 :
    5021 ∣ 4 ^ 251 + 1 ∧
    5021 % 3 = 2 ∧
    Nat.gcd 5021 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 251 5021 2 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_283 :
    3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 ∣ 4 ^ 283 + 1 ∧
    37 ∣ 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 + 1 ∧
    19 ∣ 37 + 1 ∧
    5 ∣ 4 ^ 283 + 1 ∧
    5 ∣ 19 + 1 :=
  ⟨root_divides 4 283 3108270227561166513471139050917630250627849827446163307471742778796333223910258298061 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel,
    root_divides 4 283 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_307 :
    1229 ∣ 4 ^ 307 + 1 ∧
    1229 % 3 = 2 ∧
    Nat.gcd 1229 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 307 1229 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_331 :
    589181 ∣ 4 ^ 331 + 1 ∧
    589181 % 3 = 2 ∧
    Nat.gcd 589181 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 331 589181 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_347 :
    2777 ∣ 4 ^ 347 + 1 ∧
    2777 % 3 = 2 ∧
    Nat.gcd 2777 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 347 2777 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_379 :
    4549 ∣ 4 ^ 379 + 1 ∧
    25 ∣ 4549 + 1 :=
  ⟨root_divides 4 379 4549 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_419 :
    53633 ∣ 4 ^ 419 + 1 ∧
    53633 % 3 = 2 ∧
    Nat.gcd 53633 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 419 53633 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_443 :
    773339215189 ∣ 4 ^ 443 + 1 ∧
    5 ∣ 4 ^ 443 + 1 ∧
    5 ∣ 773339215189 + 1 :=
  ⟨root_divides 4 443 773339215189 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 443 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_467 :
    13453337 ∣ 4 ^ 467 + 1 ∧
    13453337 % 3 = 2 ∧
    Nat.gcd 13453337 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 467 13453337 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_491 :
    3929 ∣ 4 ^ 491 + 1 ∧
    3929 % 3 = 2 ∧
    Nat.gcd 3929 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 491 3929 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_499 :
    1997 ∣ 4 ^ 499 + 1 ∧
    1997 % 3 = 2 ∧
    Nat.gcd 1997 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 499 1997 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_523 :
    8369 ∣ 4 ^ 523 + 1 ∧
    8369 % 3 = 2 ∧
    Nat.gcd 8369 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 523 8369 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_547 :
    67887077 ∣ 4 ^ 547 + 1 ∧
    67887077 % 3 = 2 ∧
    Nat.gcd 67887077 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 547 67887077 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_563 :
    51797 ∣ 4 ^ 563 + 1 ∧
    51797 % 3 = 2 ∧
    Nat.gcd 51797 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 563 51797 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_571 :
    94600997 ∣ 4 ^ 571 + 1 ∧
    94600997 % 3 = 2 ∧
    Nat.gcd 94600997 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 571 94600997 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_587 :
    2434616217281 ∣ 4 ^ 587 + 1 ∧
    2434616217281 % 3 = 2 ∧
    Nat.gcd 2434616217281 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 587 2434616217281 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_619 :
    2477 ∣ 4 ^ 619 + 1 ∧
    2477 % 3 = 2 ∧
    Nat.gcd 2477 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 619 2477 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_643 :
    5926025872693688636842717229 ∣ 4 ^ 643 + 1 ∧
    5926025872693688636842717229 % 3 = 2 ∧
    Nat.gcd 5926025872693688636842717229 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 643 5926025872693688636842717229 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_659 :
    5273 ∣ 4 ^ 659 + 1 ∧
    5273 % 3 = 2 ∧
    Nat.gcd 5273 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 659 5273 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_683 :
    4247404264818657138999305956174050798533446150193040233 ∣ 4 ^ 683 + 1 ∧
    4247404264818657138999305956174050798533446150193040233 % 3 = 2 ∧
    Nat.gcd 4247404264818657138999305956174050798533446150193040233 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 683 4247404264818657138999305956174050798533446150193040233 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_691 :
    11057 ∣ 4 ^ 691 + 1 ∧
    11057 % 3 = 2 ∧
    Nat.gcd 11057 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 691 11057 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_739 :
    2957 ∣ 4 ^ 739 + 1 ∧
    2957 % 3 = 2 ∧
    Nat.gcd 2957 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 739 2957 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_787 :
    14121929 ∣ 4 ^ 787 + 1 ∧
    14121929 % 3 = 2 ∧
    Nat.gcd 14121929 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 787 14121929 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_811 :
    5336381 ∣ 4 ^ 811 + 1 ∧
    5336381 % 3 = 2 ∧
    Nat.gcd 5336381 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 811 5336381 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_827 :
    36389 ∣ 4 ^ 827 + 1 ∧
    36389 % 3 = 2 ∧
    Nat.gcd 36389 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 827 36389 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_859 :
    18970157 ∣ 4 ^ 859 + 1 ∧
    18970157 % 3 = 2 ∧
    Nat.gcd 18970157 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 859 18970157 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_883 :
    3533 ∣ 4 ^ 883 + 1 ∧
    3533 % 3 = 2 ∧
    Nat.gcd 3533 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 883 3533 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_907 :
    267301538121080056247956934369 ∣ 4 ^ 907 + 1 ∧
    267301538121080056247956934369 % 3 = 2 ∧
    Nat.gcd 267301538121080056247956934369 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 907 267301538121080056247956934369 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_947 :
    189401 ∣ 4 ^ 947 + 1 ∧
    189401 % 3 = 2 ∧
    Nat.gcd 189401 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 947 189401 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_971 :
    19421 ∣ 4 ^ 971 + 1 ∧
    19421 % 3 = 2 ∧
    Nat.gcd 19421 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 971 19421 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1019 :
    223030353552686687144432969 ∣ 4 ^ 1019 + 1 ∧
    223030353552686687144432969 % 3 = 2 ∧
    Nat.gcd 223030353552686687144432969 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1019 223030353552686687144432969 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1051 :
    92489 ∣ 4 ^ 1051 + 1 ∧
    92489 % 3 = 2 ∧
    Nat.gcd 92489 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1051 92489 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1091 :
    2070456161 ∣ 4 ^ 1091 + 1 ∧
    2070456161 % 3 = 2 ∧
    Nat.gcd 2070456161 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1091 2070456161 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1123 :
    4493 ∣ 4 ^ 1123 + 1 ∧
    4493 % 3 = 2 ∧
    Nat.gcd 4493 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1123 4493 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1163 :
    37217 ∣ 4 ^ 1163 + 1 ∧
    37217 % 3 = 2 ∧
    Nat.gcd 37217 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1163 37217 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1171 :
    13152673 ∣ 4 ^ 1171 + 1 ∧
    361 ∣ 13152673 + 1 :=
  ⟨root_divides 4 1171 13152673 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_1187 :
    9497 ∣ 4 ^ 1187 + 1 ∧
    9497 % 3 = 2 ∧
    Nat.gcd 9497 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1187 9497 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1259 :
    28277141 ∣ 4 ^ 1259 + 1 ∧
    28277141 % 3 = 2 ∧
    Nat.gcd 28277141 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1259 28277141 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1283 :
    5 ∣ 4 ^ 1283 + 1 ∧
    35564761 ∣ 4 ^ 1283 + 1 ∧
    773147 ∣ 35564761 + 1 ∧
    3 ∣ 5 + 1 ∧
    3 ∣ 773147 + 1 :=
  ⟨root_divides 4 1283 5 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 1283 35564761 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1291 :
    5024694586458429351986046167371826130316951956646312584533 ∣ 4 ^ 1291 + 1 ∧
    5024694586458429351986046167371826130316951956646312584533 % 3 = 2 ∧
    Nat.gcd 5024694586458429351986046167371826130316951956646312584533 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1291 5024694586458429351986046167371826130316951956646312584533 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

#print axioms cert_1291
end ResidualNumerals
