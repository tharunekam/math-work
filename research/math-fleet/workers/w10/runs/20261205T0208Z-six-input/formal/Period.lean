import Mathlib

namespace MO511399.Period

abbrev M : ℕ := 2296392840
abbrev D : ℕ := 6090

/-- Positive norm-one unit in a prescribed residue class. -/
def HasUnit (r s : ℕ) : Prop :=
  ∃ u v : ℕ, let A := M*u+r; let B := M*v+s
    A^2 = 1 + D*B^2 ∧ 1 < A ∧ 0 < B

private theorem compose {r s t w r' s' q₁ q₂ : ℕ}
    (h : HasUnit r s) (k : HasUnit t w)
    (hr : r*t+D*s*w = M*q₁+r') (hs : r*w+s*t=M*q₂+s') : HasUnit r' s' := by
  obtain ⟨u,v,hn,hu,hv⟩ := h
  obtain ⟨e,f,hm,he,hf⟩ := k
  let c := M * (u*e+D*v*f) + u*t+e*r+D*(v*w+f*s)
  let g := M * (u*f+v*e) + u*w+f*r+v*t+e*s
  refine ⟨c+q₁, g+q₂, ?_⟩
  dsimp only
  have hA : M*(c+q₁)+r' = (M*u+r)*(M*e+t)+D*(M*v+s)*(M*f+w) := by
    calc
      _ = M*c+(M*q₁+r') := by ring
      _ = _ := by rw [← hr]; dsimp [c]; ring
  have hB : M*(g+q₂)+s' = (M*u+r)*(M*f+w)+(M*v+s)*(M*e+t) := by
    calc
      _ = M*g+(M*q₂+s') := by ring
      _ = _ := by rw [← hs]; dsimp [g]; ring
  rw [hA,hB]
  constructor
  · generalize h₀ : M*u+r = a at hn hu ⊢
    generalize h₁ : M*v+s = b at hn hv ⊢
    generalize h₂ : M*e+t = e' at hm he ⊢
    generalize h₃ : M*f+w = f' at hm hf ⊢
    calc
      _ = a^2*e'^2 + D^2*b^2*f'^2 + 2*D*a*e'*b*f' := by ring
      _ = 1+D*(a^2*f'^2+b^2*e'^2+2*a*f'*b*e') := by rw [hn,hm]; ring
      _ = _ := by ring
  · have hmul : 1 < (M*u+r)*(M*e+t) := by
      have h₂ : 2*2 ≤ (M*u+r)*(M*e+t) := Nat.mul_le_mul hu he
      omega
    have hpos : 0 < (M*u+r)*(M*f+w) := Nat.mul_pos (by omega) hf
    exact ⟨by omega, by omega⟩

/-- A binary addition-chain certificate produces the congruence-preserving unit. -/
theorem period : HasUnit 1 0 := by
  have h₁ : HasUnit 2029 26 := ⟨0,0,by decide,by decide,by decide⟩
  have step2 : HasUnit 8233681 105508 := compose (q₁ := 0) (q₂ := 0) h₁ h₁ (by decide) (by decide)
  have step3 : HasUnit 1262775709 428151438 := compose (q₁ := 14) (q₂ := 0) step2 h₁ (by decide) (by decide)
  have step6 : HasUnit 2097322921 1080244044 := compose (q₁ := 486839505433) (q₂ := 470876956) step3 step3 (by decide) (by decide)
  have step7 : HasUnit 1569906589 473363702 := compose (q₁ := 76337) (q₂ := 978) step6 h₁ (by decide) (by decide)
  have step14 : HasUnit 1792847281 1898967196 := compose (q₁ := 595312063600) (q₂ := 647220964) step7 step7 (by decide) (by decide)
  have step28 : HasUnit 1033180681 636664112 := compose (q₁ := 9564661265583) (q₂ := 2965135681) step14 step14 (by decide) (by decide)
  have step29 : HasUnit 2059542589 524690794 := compose (q₁ := 44811) (q₂ := 574) step28 h₁ (by decide) (by decide)
  have step58 : HasUnit 725440801 2069421092 := compose (q₁ := 731939806154) (q₂ := 941148236) step29 step29 (by decide) (by decide)
  have step59 : HasUnit 2069335309 1539602254 := compose (q₁ := 143330) (q₂ := 1836) step58 h₁ (by decide) (by decide)
  have step118 : HasUnit 1714505521 1346195492 := compose (q₁ := 6288064593860) (q₂ := 2774745897) step59 step59 (by decide) (by decide)
  have step119 : HasUnit 514558309 1965246094 := compose (q₁ := 94337) (q₂ := 1208) step118 h₁ (by decide) (by decide)
  have step238 : HasUnit 1548321601 389745692 := compose (q₁ := 10242592172968) (q₂ := 880714910) step119 step119 (by decide) (by decide)
  have step239 : HasUnit 1447205269 2052555454 := compose (q₁ := 28241) (q₂ := 361) step238 h₁ (by decide) (by decide)
  have step478 : HasUnit 685539121 1517777972 := compose (q₁ := 11173683290102) (q₂ := 2587073967) step239 step239 (by decide) (by decide)
  have step479 : HasUnit 2205410269 1857974014 := compose (q₁ := 105258) (q₂ := 1348) step478 h₁ (by decide) (by decide)
  have step958 : HasUnit 575772961 1767358052 := compose (q₁ := 9156950046906) (q₂ := 3568722997) step479 step479 (by decide) (by decide)
  have step1916 : HasUnit 1790508721 1565331904 := compose (q₁ := 8283764863974) (q₂ := 886256881) step958 step958 (by decide) (by decide)
  have step1917 : HasUnit 430394509 772505442 := compose (q₁ := 109514) (q₂ := 1403) step1916 h₁ (by decide) (by decide)
  have step3834 : HasUnit 319944241 1865340396 := compose (q₁ := 1582691751540) (q₂ := 289569009) step1917 step1917 (by decide) (by decide)
  have step3835 : HasUnit 2128091629 1749634910 := compose (q₁ := 128900) (q₂ := 1651) step3834 h₁ (by decide) (by decide)
  have step7670 : HasUnit 759715321 173909620 := compose (q₁ := 8120288640323) (q₂ := 3242810499) step3835 step3835 (by decide) (by decide)
  have step15340 : HasUnit 156732241 824544440 := compose (q₁ := 80459453520) (q₂ := 115068990) step7670 step7670 (by decide) (by decide)
  have step30680 : HasUnit 130204201 2249270560 := compose (q₁ := 1803025297807) (q₂ := 112552778) step15340 step15340 (by decide) (by decide)
  have step30681 : HasUnit 2034062029 1926309546 := compose (q₁ := 155205) (q₂ := 1988) step30680 h₁ (by decide) (by decide)
  have step61362 : HasUnit 2279511361 1511599068 := compose (q₁ := 9842439838138) (q₂ := 3412511165) step30681 step30681 (by decide) (by decide)
  have step61363 : HasUnit 653264149 911149118 := compose (q₁ := 106241) (q₂ := 1361) step61362 h₁ (by decide) (by decide)
  have step122726 : HasUnit 1197610681 1331574724 := compose (q₁ := 2201844693877) (q₂ := 518396541) step61363 step61363 (by decide) (by decide)
  have step122727 : HasUnit 898033429 195513102 := compose (q₁ := 92872) (q₂ := 1190) step122726 h₁ (by decide) (by decide)
  have step245454 : HasUnit 984168361 1533243276 := compose (q₁ := 101724313831) (q₂ := 152915736) step122727 step122727 (by decide) (by decide)
  have step245455 : HasUnit 401503549 1962757790 := compose (q₁ := 106589) (q₂ := 1365) step245454 h₁ (by decide) (by decide)
  have step490910 : HasUnit 13130041 535173940 := compose (q₁ := 10216626390079) (q₂ := 686340947) step245455 step245455 (by decide) (by decide)
  have step490911 : HasUnit 1630002709 15492006 := compose (q₁ := 36912) (q₂ := 473) step490910 h₁ (by decide) (by decide)
  have step981822 : HasUnit 2273591881 10671588 := compose (q₁ := 1793474731) (q₂ := 21992763) step490911 step490911 (by decide) (by decide)
  have step1963644 : HasUnit 2119758481 2096961336 := compose (q₁ := 2553032796) (q₂ := 21131258) step981822 step981822 (by decide) (by decide)
  have step3927288 : HasUnit 49036681 1951974432 := compose (q₁ := 11663390598323) (q₂ := 3871333770) step1963644 step1963644 (by decide) (by decide)
  have step7854576 : HasUnit 1314928441 287950464 := compose (q₁ := 10104606440147) (q₂ := 83364088) step3927288 step3927288 (by decide) (by decide)
  have step7854577 : HasUnit 1074351109 709956962 := compose (q₁ := 21016) (q₂ := 269) step7854576 h₁ (by decide) (by decide)
  have step15709154 : HasUnit 1398361441 681241636 := compose (q₁ := 1337206336860) (q₂ := 664296662) step7854577 step7854577 (by decide) (by decide)
  have step15709155 : HasUnit 569977309 1722294630 := compose (q₁ := 48208) (q₂ := 617) step15709154 h₁ (by decide) (by decide)
  have step31418310 : HasUnit 1 1148196420 := compose (q₁ := 7866722194022) (q₂ := 854965963) step15709155 step15709155 (by decide) (by decide)
  have step62836620 : HasUnit 1 0 := compose (q₁ := 3496258098900) (q₂ := 1) step31418310 step31418310 (by decide) (by decide)
  exact step62836620

end MO511399.Period

#print axioms MO511399.Period.period
