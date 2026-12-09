import ResidualNumeralRules

namespace ResidualNumerals

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem cert_1307 :
    684869 ∣ 4 ^ 1307 + 1 ∧
    684869 % 3 = 2 ∧
    Nat.gcd 684869 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1307 684869 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1427 :
    713501 ∣ 4 ^ 1427 + 1 ∧
    713501 % 3 = 2 ∧
    Nat.gcd 713501 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1427 713501 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1451 :
    133493 ∣ 4 ^ 1451 + 1 ∧
    133493 % 3 = 2 ∧
    Nat.gcd 133493 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1451 133493 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1459 :
    30277164043193 ∣ 4 ^ 1459 + 1 ∧
    30277164043193 % 3 = 2 ∧
    Nat.gcd 30277164043193 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1459 30277164043193 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1483 :
    26071141 ∣ 4 ^ 1483 + 1 ∧
    13035571 ∣ 26071141 + 1 ∧
    121 ∣ 13035571 + 1 :=
  ⟨root_divides 4 1483 26071141 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1499 :
    36123396542237915182866917 ∣ 4 ^ 1499 + 1 ∧
    36123396542237915182866917 % 3 = 2 ∧
    Nat.gcd 36123396542237915182866917 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1499 36123396542237915182866917 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1523 :
    108020109149 ∣ 4 ^ 1523 + 1 ∧
    108020109149 % 3 = 2 ∧
    Nat.gcd 108020109149 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1523 108020109149 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1531 :
    108970457 ∣ 4 ^ 1531 + 1 ∧
    108970457 % 3 = 2 ∧
    Nat.gcd 108970457 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1531 108970457 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1571 :
    691241 ∣ 4 ^ 1571 + 1 ∧
    691241 % 3 = 2 ∧
    Nat.gcd 691241 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1571 691241 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1579 :
    6317 ∣ 4 ^ 1579 + 1 ∧
    6317 % 3 = 2 ∧
    Nat.gcd 6317 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1579 6317 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1619 :
    12953 ∣ 4 ^ 1619 + 1 ∧
    12953 % 3 = 2 ∧
    Nat.gcd 12953 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1619 12953 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1627 :
    45557 ∣ 4 ^ 1627 + 1 ∧
    45557 % 3 = 2 ∧
    Nat.gcd 45557 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1627 45557 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1667 :
    38180969 ∣ 4 ^ 1667 + 1 ∧
    38180969 % 3 = 2 ∧
    Nat.gcd 38180969 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1667 38180969 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1699 :
    67961 ∣ 4 ^ 1699 + 1 ∧
    67961 % 3 = 2 ∧
    Nat.gcd 67961 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1699 67961 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1723 :
    136992911173 ∣ 4 ^ 1723 + 1 ∧
    9785207941 ∣ 136992911173 + 1 ∧
    1759 ∣ 9785207941 + 1 ∧
    5 ∣ 4 ^ 1723 + 1 ∧
    5 ∣ 1759 + 1 :=
  ⟨root_divides 4 1723 136992911173 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel,
    root_divides 4 1723 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_1747 :
    27953 ∣ 4 ^ 1747 + 1 ∧
    27953 % 3 = 2 ∧
    Nat.gcd 27953 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1747 27953 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1787 :
    264375929 ∣ 4 ^ 1787 + 1 ∧
    264375929 % 3 = 2 ∧
    Nat.gcd 264375929 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1787 264375929 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1811 :
    14489 ∣ 4 ^ 1811 + 1 ∧
    14489 % 3 = 2 ∧
    Nat.gcd 14489 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1811 14489 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_1867 :
    44809 ∣ 4 ^ 1867 + 1 ∧
    5 ∣ 4 ^ 1867 + 1 ∧
    5 ∣ 44809 + 1 :=
  ⟨root_divides 4 1867 44809 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 1867 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_1907 :
    1807837 ∣ 4 ^ 1907 + 1 ∧
    903919 ∣ 1807837 + 1 ∧
    5 ∣ 4 ^ 1907 + 1 ∧
    5 ∣ 903919 + 1 :=
  ⟨root_divides 4 1907 1807837 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    root_divides 4 1907 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_1931 :
    8550469 ∣ 4 ^ 1931 + 1 ∧
    5 ∣ 4 ^ 1931 + 1 ∧
    5 ∣ 8550469 + 1 :=
  ⟨root_divides 4 1931 8550469 3 (by decide) (by decide) (by decide +kernel),
    root_divides 4 1931 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_1979 :
    252587078442657646537 ∣ 4 ^ 1979 + 1 ∧
    29 ∣ 252587078442657646537 + 1 ∧
    5 ∣ 4 ^ 1979 + 1 ∧
    5 ∣ 29 + 1 :=
  ⟨root_divides 4 1979 252587078442657646537 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    root_divides 4 1979 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_1987 :
    7949 ∣ 4 ^ 1987 + 1 ∧
    7949 % 3 = 2 ∧
    Nat.gcd 7949 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 1987 7949 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2003 :
    250739578049 ∣ 4 ^ 2003 + 1 ∧
    250739578049 % 3 = 2 ∧
    Nat.gcd 250739578049 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2003 250739578049 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2011 :
    24133 ∣ 4 ^ 2011 + 1 ∧
    1097 ∣ 24133 + 1 ∧
    9 ∣ 1097 + 1 :=
  ⟨root_divides 4 2011 24133 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2027 :
    16217 ∣ 4 ^ 2027 + 1 ∧
    16217 % 3 = 2 ∧
    Nat.gcd 16217 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2027 16217 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2083 :
    5082521 ∣ 4 ^ 2083 + 1 ∧
    5082521 % 3 = 2 ∧
    Nat.gcd 5082521 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2083 5082521 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2099 :
    92357 ∣ 4 ^ 2099 + 1 ∧
    92357 % 3 = 2 ∧
    Nat.gcd 92357 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2099 92357 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2131 :
    33584561 ∣ 4 ^ 2131 + 1 ∧
    33584561 % 3 = 2 ∧
    Nat.gcd 33584561 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2131 33584561 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2179 :
    409199473997 ∣ 4 ^ 2179 + 1 ∧
    409199473997 % 3 = 2 ∧
    Nat.gcd 409199473997 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2179 409199473997 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2203 :
    26437 ∣ 4 ^ 2203 + 1 ∧
    13219 ∣ 26437 + 1 ∧
    5 ∣ 4 ^ 2203 + 1 ∧
    5 ∣ 13219 + 1 :=
  ⟨root_divides 4 2203 26437 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    root_divides 4 2203 5 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_2243 :
    71777 ∣ 4 ^ 2243 + 1 ∧
    71777 % 3 = 2 ∧
    Nat.gcd 71777 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2243 71777 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2251 :
    837373 ∣ 4 ^ 2251 + 1 ∧
    71 ∣ 837373 + 1 ∧
    9 ∣ 71 + 1 :=
  ⟨root_divides 4 2251 837373 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2267 :
    434417855820434767471513 ∣ 4 ^ 2267 + 1 ∧
    2393 ∣ 434417855820434767471513 + 1 ∧
    9 ∣ 2393 + 1 :=
  ⟨root_divides 4 2267 434417855820434767471513 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2339 :
    355529 ∣ 4 ^ 2339 + 1 ∧
    355529 % 3 = 2 ∧
    Nat.gcd 355529 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2339 355529 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2347 :
    628997 ∣ 4 ^ 2347 + 1 ∧
    628997 % 3 = 2 ∧
    Nat.gcd 628997 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2347 628997 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2371 :
    493169 ∣ 4 ^ 2371 + 1 ∧
    493169 % 3 = 2 ∧
    Nat.gcd 493169 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2371 493169 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2411 :
    18233804717 ∣ 4 ^ 2411 + 1 ∧
    18233804717 % 3 = 2 ∧
    Nat.gcd 18233804717 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2411 18233804717 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2459 :
    4150793 ∣ 4 ^ 2459 + 1 ∧
    4150793 % 3 = 2 ∧
    Nat.gcd 4150793 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2459 4150793 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2467 :
    1090384397 ∣ 4 ^ 2467 + 1 ∧
    1090384397 % 3 = 2 ∧
    Nat.gcd 1090384397 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2467 1090384397 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2531 :
    20249 ∣ 4 ^ 2531 + 1 ∧
    20249 % 3 = 2 ∧
    Nat.gcd 20249 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2531 20249 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2539 :
    101561 ∣ 4 ^ 2539 + 1 ∧
    101561 % 3 = 2 ∧
    Nat.gcd 101561 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2539 101561 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2579 :
    30949 ∣ 4 ^ 2579 + 1 ∧
    25 ∣ 30949 + 1 :=
  ⟨root_divides 4 2579 30949 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_10000499 :
    120005989 ∣ 4 ^ 10000499 + 1 ∧
    5 ∣ 4 ^ 10000499 + 1 ∧
    5 ∣ 120005989 + 1 :=
  ⟨root_divides 4 10000499 120005989 6 (by decide) (by decide) (by decide +kernel),
    root_divides 4 10000499 5 6 (by decide) (by decide) (by decide +kernel),
    by decide +kernel⟩

theorem cert_2683 :
    10733 ∣ 4 ^ 2683 + 1 ∧
    10733 % 3 = 2 ∧
    Nat.gcd 10733 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2683 10733 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

theorem cert_2699 :
    25669713977 ∣ 4 ^ 2699 + 1 ∧
    25669713977 % 3 = 2 ∧
    Nat.gcd 25669713977 (2*5*23*41*53*97) = 1 :=
  ⟨root_divides 4 2699 25669713977 3 (by decide) (by decide) (by decide +kernel),
    by decide +kernel,
    by decide +kernel⟩

#print axioms cert_2699
end ResidualNumerals
