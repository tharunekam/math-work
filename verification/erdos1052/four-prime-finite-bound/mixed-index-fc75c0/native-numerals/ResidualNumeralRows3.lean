import ResidualNumeralRules

namespace ResidualNumerals

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem cert_2707 :
    62629153 ∣ 4 ^ 2707 + 1 ∧
    49 ∣ 62629153 + 1 :=
  ⟨root_divides 4 2707 62629153 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_2731 :
    305873 ∣ 4 ^ 2731 + 1 ∧
    305873 % 3 = 2 ∧
    Nat.gcd 305873 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2731 305873 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2803 :
    11213 ∣ 4 ^ 2803 + 1 ∧
    11213 % 3 = 2 ∧
    Nat.gcd 11213 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2803 11213 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2819 :
    293177 ∣ 4 ^ 2819 + 1 ∧
    293177 % 3 = 2 ∧
    Nat.gcd 293177 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2819 293177 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2843 :
    45021749 ∣ 4 ^ 2843 + 1 ∧
    45021749 % 3 = 2 ∧
    Nat.gcd 45021749 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2843 45021749 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2851 :
    250889 ∣ 4 ^ 2851 + 1 ∧
    250889 % 3 = 2 ∧
    Nat.gcd 250889 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2851 250889 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2939 :
    199853 ∣ 4 ^ 2939 + 1 ∧
    199853 % 3 = 2 ∧
    Nat.gcd 199853 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2939 199853 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2963 :
    896781581 ∣ 4 ^ 2963 + 1 ∧
    896781581 % 3 = 2 ∧
    Nat.gcd 896781581 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2963 896781581 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2971 :
    125579422939736807686037 ∣ 4 ^ 2971 + 1 ∧
    125579422939736807686037 % 3 = 2 ∧
    Nat.gcd 125579422939736807686037 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2971 125579422939736807686037 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3011 :
    7220236266209 ∣ 4 ^ 3011 + 1 ∧
    7220236266209 % 3 = 2 ∧
    Nat.gcd 7220236266209 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3011 7220236266209 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3019 :
    3034173155873 ∣ 4 ^ 3019 + 1 ∧
    3034173155873 % 3 = 2 ∧
    Nat.gcd 3034173155873 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3019 3034173155873 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3067 :
    12269 ∣ 4 ^ 3067 + 1 ∧
    12269 % 3 = 2 ∧
    Nat.gcd 12269 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3067 12269 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3083 :
    4680277611337 ∣ 4 ^ 3083 + 1 ∧
    334305543667 ∣ 4680277611337 + 1 ∧
    37 ∣ 334305543667 + 1 ∧
    19 ∣ 37 + 1 ∧
    5 ∣ 4 ^ 3083 + 1 ∧
    5 ∣ 19 + 1 :=
  ⟨root_divides 4 3083 4680277611337 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    root_divides 4 3083 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_3163 :
    12653 ∣ 4 ^ 3163 + 1 ∧
    12653 % 3 = 2 ∧
    Nat.gcd 12653 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3163 12653 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3187 :
    50993 ∣ 4 ^ 3187 + 1 ∧
    50993 % 3 = 2 ∧
    Nat.gcd 50993 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3187 50993 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3203 :
    9557753 ∣ 4 ^ 3203 + 1 ∧
    9557753 % 3 = 2 ∧
    Nat.gcd 9557753 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3203 9557753 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3251 :
    22447243681389111753781 ∣ 4 ^ 3251 + 1 ∧
    88374975123579180133 ∣ 22447243681389111753781 + 1 ∧
    6312498223112798581 ∣ 88374975123579180133 + 1 ∧
    479600229684911 ∣ 6312498223112798581 + 1 ∧
    49 ∣ 479600229684911 + 1 :=
  ⟨root_divides 4 3251 22447243681389111753781 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel,
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3259 :
    13037 ∣ 4 ^ 3259 + 1 ∧
    13037 % 3 = 2 ∧
    Nat.gcd 13037 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3259 13037 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3299 :
    26393 ∣ 4 ^ 3299 + 1 ∧
    26393 % 3 = 2 ∧
    Nat.gcd 26393 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3299 26393 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3307 :
    13229 ∣ 4 ^ 3307 + 1 ∧
    13229 % 3 = 2 ∧
    Nat.gcd 13229 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3307 13229 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3323 :
    454651783349 ∣ 4 ^ 3323 + 1 ∧
    454651783349 % 3 = 2 ∧
    Nat.gcd 454651783349 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3323 454651783349 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3331 :
    1252457 ∣ 4 ^ 3331 + 1 ∧
    1252457 % 3 = 2 ∧
    Nat.gcd 1252457 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3331 1252457 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3347 :
    321313 ∣ 4 ^ 3347 + 1 ∧
    59 ∣ 321313 + 1 ∧
    5 ∣ 4 ^ 3347 + 1 ∧
    5 ∣ 59 + 1 :=
  ⟨root_divides 4 3347 321313 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    root_divides 4 3347 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_3371 :
    2534993 ∣ 4 ^ 3371 + 1 ∧
    2534993 % 3 = 2 ∧
    Nat.gcd 2534993 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3371 2534993 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3467 :
    27737 ∣ 4 ^ 3467 + 1 ∧
    27737 % 3 = 2 ∧
    Nat.gcd 27737 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3467 27737 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3491 :
    69821 ∣ 4 ^ 3491 + 1 ∧
    69821 % 3 = 2 ∧
    Nat.gcd 69821 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3491 69821 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3499 :
    13997 ∣ 4 ^ 3499 + 1 ∧
    13997 % 3 = 2 ∧
    Nat.gcd 13997 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3499 13997 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3539 :
    2491457 ∣ 4 ^ 3539 + 1 ∧
    2491457 % 3 = 2 ∧
    Nat.gcd 2491457 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3539 2491457 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3547 :
    18955169 ∣ 4 ^ 3547 + 1 ∧
    18955169 % 3 = 2 ∧
    Nat.gcd 18955169 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3547 18955169 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3571 :
    553747829 ∣ 4 ^ 3571 + 1 ∧
    553747829 % 3 = 2 ∧
    Nat.gcd 553747829 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3571 553747829 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3643 :
    43717 ∣ 4 ^ 3643 + 1 ∧
    21859 ∣ 43717 + 1 ∧
    5 ∣ 4 ^ 3643 + 1 ∧
    5 ∣ 21859 + 1 :=
  ⟨root_divides 4 3643 43717 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    root_divides 4 3643 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_3659 :
    468353 ∣ 4 ^ 3659 + 1 ∧
    468353 % 3 = 2 ∧
    Nat.gcd 468353 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3659 468353 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3691 :
    103349 ∣ 4 ^ 3691 + 1 ∧
    103349 % 3 = 2 ∧
    Nat.gcd 103349 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3691 103349 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3739 :
    14957 ∣ 4 ^ 3739 + 1 ∧
    14957 % 3 = 2 ∧
    Nat.gcd 14957 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3739 14957 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3779 :
    166502741 ∣ 4 ^ 3779 + 1 ∧
    166502741 % 3 = 2 ∧
    Nat.gcd 166502741 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3779 166502741 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3803 :
    365089 ∣ 4 ^ 3803 + 1 ∧
    5 ∣ 4 ^ 3803 + 1 ∧
    5 ∣ 365089 + 1 :=
  ⟨root_divides 4 3803 365089 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 3803 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_3851 :
    30809 ∣ 4 ^ 3851 + 1 ∧
    30809 % 3 = 2 ∧
    Nat.gcd 30809 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3851 30809 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3907 :
    15629 ∣ 4 ^ 3907 + 1 ∧
    15629 % 3 = 2 ∧
    Nat.gcd 15629 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3907 15629 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3923 :
    4315301 ∣ 4 ^ 3923 + 1 ∧
    4315301 % 3 = 2 ∧
    Nat.gcd 4315301 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3923 4315301 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3931 :
    298757 ∣ 4 ^ 3931 + 1 ∧
    298757 % 3 = 2 ∧
    Nat.gcd 298757 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 3931 298757 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_3947 :
    170368309 ∣ 4 ^ 3947 + 1 ∧
    5 ∣ 4 ^ 3947 + 1 ∧
    5 ∣ 170368309 + 1 :=
  ⟨root_divides 4 3947 170368309 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 3947 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_4003 :
    624469 ∣ 4 ^ 4003 + 1 ∧
    5 ∣ 4 ^ 4003 + 1 ∧
    5 ∣ 624469 + 1 :=
  ⟨root_divides 4 4003 624469 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 4003 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_4019 :
    1006649106109 ∣ 4 ^ 4019 + 1 ∧
    5 ∣ 4 ^ 4019 + 1 ∧
    5 ∣ 1006649106109 + 1 :=
  ⟨root_divides 4 4019 1006649106109 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 4019 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_4027 :
    64433 ∣ 4 ^ 4027 + 1 ∧
    64433 % 3 = 2 ∧
    Nat.gcd 64433 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 4027 64433 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_4051 :
    11634473 ∣ 4 ^ 4051 + 1 ∧
    11634473 % 3 = 2 ∧
    Nat.gcd 11634473 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 4051 11634473 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_4091 :
    32842549 ∣ 4 ^ 4091 + 1 ∧
    25 ∣ 32842549 + 1 :=
  ⟨root_divides 4 4091 32842549 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_7070281 :
    1640305193 ∣ 4 ^ 7070281 + 1 ∧
    1640305193 % 3 = 2 ∧
    Nat.gcd 1640305193 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 7070281 1640305193 6 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

#print axioms cert_7070281
end ResidualNumerals
