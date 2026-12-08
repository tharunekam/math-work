import VaughanPrimeWheel

/-! The 192 invertible classes which are one modulo 1260 split explicitly
modulo 13 and 17. The retained predicates describe the uncovered classes of
this finite bank for each of the two weights. -/

namespace SierpinskiPrimeWheel

open SierpinskiNormalForms SierpinskiSquareDivisors

def firstLeft (n : ℕ) : Bool :=
  ([1,2,3,7,9,10].contains (n%13) && [1,2,4,5,6,7,9,13,15].contains (n%17)) ||
  (n%13==5 && [2,6,9,13,15].contains (n%17))

def secondLeft (n : ℕ) : Bool :=
  [1,2,3,7,8,9,10].contains (n%13) && [1,2,5,6,7,9,15].contains (n%17)

def eitherLeft (n : ℕ) : Bool :=
  [1,2,3,7,9,10].contains (n%13) && [1,2,5,6,7,9,15].contains (n%17)

def longRows : List (ℕ × Option Cert × Option Cert) := [
  (2521, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (3781, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (6301, some ⟨119,12,1,true,12,false⟩, some ⟨119,12,6,false,1,false⟩),
  (7561, some ⟨39,4,1,false,4,true⟩, some ⟨34,7,1,false,1,true⟩),
  (11341, none, some ⟨34,91,1,false,1,true⟩),
  (12601, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (15121, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (16381, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (18901, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (20161, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (22681, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (23941, some ⟨39,4,1,false,4,true⟩, none),
  (26461, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (27721, some ⟨34,91,1,true,7,false⟩, some ⟨34,91,1,true,13,false⟩),
  (28981, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (35281, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (36541, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (37801, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (39061, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (40321, some ⟨39,4,1,false,4,true⟩, some ⟨119,12,1,false,6,false⟩),
  (41581, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (42841, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (44101, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (45361, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (49141, some ⟨119,12,1,true,12,false⟩, some ⟨119,12,6,false,1,false⟩),
  (51661, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (55441, none, some ⟨34,7,1,false,1,true⟩),
  (56701, some ⟨39,4,1,false,4,true⟩, none),
  (57961, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (59221, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (60481, some ⟨34,91,1,false,91,true⟩, some ⟨34,91,1,false,7,false⟩),
  (61741, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (63001, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (65521, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (68041, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (69301, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (70561, some ⟨119,12,1,true,12,false⟩, some ⟨119,12,6,false,1,false⟩),
  (71821, none, some ⟨34,7,1,false,1,true⟩),
  (73081, some ⟨39,4,1,false,4,true⟩, none),
  (75601, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (76861, some ⟨34,91,1,false,1,true⟩, some ⟨34,91,1,false,13,true⟩),
  (78121, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (79381, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (80641, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (81901, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (84421, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (85681, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (86941, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (89461, some ⟨39,4,1,false,4,true⟩, none),
  (91981, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (93241, none, some ⟨34,91,1,false,13,false⟩),
  (94501, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (98281, none, some ⟨34,7,1,false,1,true⟩),
  (100801, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (102061, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (103321, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (104581, some ⟨119,12,1,false,3,true⟩, some ⟨119,12,1,false,6,false⟩),
  (105841, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (108361, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (109621, some ⟨34,91,7,true,13,false⟩, some ⟨34,91,1,true,13,false⟩),
  (110881, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (113401, some ⟨119,12,1,true,12,false⟩, some ⟨119,12,6,false,1,false⟩),
  (114661, none, some ⟨34,7,1,false,1,true⟩),
  (118441, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (119701, none, some ⟨34,7,1,false,1,true⟩),
  (122221, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (123481, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (124741, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (126001, some ⟨119,12,1,false,3,true⟩, some ⟨34,91,1,false,91,false⟩),
  (127261, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (129781, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (133561, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (134821, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (136081, none, some ⟨34,7,1,false,1,true⟩),
  (141121, some ⟨39,4,1,false,1,true⟩, some ⟨34,7,1,false,1,true⟩),
  (142381, none, some ⟨34,91,1,true,13,false⟩),
  (143641, some ⟨9,442,1,false,13,true⟩, some ⟨9,442,1,false,13,true⟩),
  (144901, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (146161, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (147421, some ⟨119,12,1,false,3,true⟩, some ⟨119,12,1,false,6,false⟩),
  (149941, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (151201, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (154981, some ⟨39,4,1,false,4,true⟩, none),
  (156241, some ⟨119,12,1,true,12,false⟩, some ⟨119,12,6,false,1,false⟩),
  (157501, some ⟨39,4,1,false,1,true⟩, some ⟨34,7,1,false,1,true⟩),
  (158761, none, some ⟨34,91,1,false,1,true⟩),
  (162541, none, some ⟨34,7,1,false,1,true⟩),
  (166321, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (167581, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (168841, some ⟨119,12,1,false,3,true⟩, some ⟨119,12,1,false,6,false⟩),
  (170101, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (171361, some ⟨39,4,1,false,4,true⟩, none),
  (172621, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (173881, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (175141, some ⟨34,91,1,true,91,false⟩, some ⟨34,91,1,true,13,false⟩),
  (176401, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (177661, some ⟨119,12,1,true,12,false⟩, some ⟨119,12,6,false,1,false⟩),
  (178921, none, some ⟨34,7,1,false,1,true⟩),
  (182701, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (183961, some ⟨39,4,1,true,4,false⟩, some ⟨34,7,1,false,1,true⟩),
  (186481, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (187741, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (189001, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (190261, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (191521, some ⟨34,91,1,false,13,true⟩, some ⟨34,91,1,false,1,false⟩),
  (192781, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (194041, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (199081, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (200341, some ⟨39,4,1,true,4,false⟩, some ⟨34,7,1,false,1,true⟩),
  (204121, some ⟨39,4,1,false,4,true⟩, none),
  (205381, none, some ⟨34,7,1,false,1,true⟩),
  (206641, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (207901, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (209161, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (210421, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (211681, some ⟨119,12,1,false,3,true⟩, some ⟨119,12,1,false,6,false⟩),
  (212941, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (215461, some ⟨14,663,1,false,3,true⟩, some ⟨14,663,1,false,3,true⟩),
  (216721, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (220501, some ⟨39,4,1,false,4,true⟩, some ⟨119,12,6,false,1,false⟩),
  (221761, none, some ⟨34,7,1,false,1,true⟩),
  (223021, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (225541, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (226801, none, some ⟨34,7,1,false,1,true⟩),
  (229321, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (231841, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (233101, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (234361, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (236881, some ⟨14,51,1,true,51,false⟩, some ⟨14,51,1,true,51,false⟩),
  (239401, some ⟨39,4,1,false,1,true⟩, some ⟨39,4,1,false,2,false⟩),
  (240661, none, some ⟨34,91,1,true,13,false⟩),
  (241921, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (243181, none, some ⟨34,7,1,false,1,true⟩),
  (248221, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (249481, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (250741, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (252001, some ⟨34,7,1,true,7,false⟩, some ⟨34,7,7,false,1,false⟩),
  (253261, some ⟨34,7,1,false,7,true⟩, some ⟨34,7,1,false,7,false⟩),
  (254521, some ⟨119,12,1,false,3,true⟩, some ⟨119,12,1,false,6,false⟩),
  (255781, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩),
  (257041, some ⟨34,91,1,true,13,false⟩, some ⟨34,91,1,true,13,false⟩),
  (258301, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (264601, some ⟨14,39,1,false,1,true⟩, some ⟨14,39,1,false,1,true⟩),
  (265861, some ⟨39,4,1,true,4,false⟩, some ⟨39,4,2,false,1,false⟩),
  (269641, some ⟨39,4,1,false,4,true⟩, some ⟨34,7,1,false,1,true⟩),
  (272161, some ⟨9,34,1,false,1,true⟩, some ⟨9,34,1,false,1,true⟩),
  (273421, some ⟨34,91,7,false,13,true⟩, some ⟨34,91,1,true,13,false⟩),
  (274681, some ⟨9,26,1,false,26,false⟩, some ⟨9,26,1,false,26,false⟩),
  (275941, some ⟨119,12,1,false,3,true⟩, some ⟨119,12,1,false,6,false⟩),
  (277201, some ⟨34,7,1,false,1,true⟩, some ⟨34,7,1,false,1,false⟩)
]

def longLookup (r : ℕ) (second : Bool) : Option Cert :=
  (longRows.find? (fun row => row.1==r)).bind (fun row => if second then row.2.2 else row.2.1)

def longValid (r : ℕ) (s : Bool) : Bool :=
  match longLookup r s with
  | none => false
  | some c => decide (valid 278460 r s c)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem longTable : ∀ j : Fin 221, let r := 1+1260*j.val; r%13≠0 → r%17≠0 →
    (firstLeft r=true ∨ longValid r false=true) ∧
      (secondLeft r=true ∨ longValid r true=true) ∧
      (eitherLeft r=true ↔ firstLeft r=true ∧ secondLeft r=true) := by decide

private theorem liftLong {n r : ℕ} {s : Bool} (t : longValid r s=true) (k : ℕ)
    (en : n=r+278460*k) : branch n (weight s n) := by
  cases ec : longLookup r s with
  | none => simp [longValid,ec] at t
  | some cert =>
    have ok : valid 278460 r s cert := by simpa only [longValid,ec,decide_eq_true_eq] using t
    obtain ⟨x,lo,hi,xf,a,b,ad,bd,fit⟩ := certificate_sound ok k en
    exact ⟨x,a,b,lo,hi,ad,bd,by simpa only [xf] using fit⟩

theorem extra_wheel_progressions {n : ℕ} (base : n%1260=1) (h13 : n%13≠0) (h17 : n%17≠0) :
    (firstLeft n=true ∨ branch n 1) ∧ (secondLeft n=true ∨ branch n n) ∧
    (eitherLeft n=true ↔ firstLeft n=true ∧ secondLeft n=true) := by
  let r := n%278460
  have hr : r<278460 := Nat.mod_lt _ (by decide)
  let j : Fin 221 := ⟨r/1260,by omega⟩
  have r0 : r%1260=1 := by simpa only [r,Nat.mod_mod_of_dvd n (by decide : 1260∣278460)] using base
  have r13 : r%13=n%13 := Nat.mod_mod_of_dvd n (by decide)
  have r17 : r%17=n%17 := Nat.mod_mod_of_dvd n (by decide)
  have idx : 1+1260*j.val=r := by
    change 1+1260*(r/1260)=r
    have div:=Nat.mod_add_div r 1260
    omega
  have tab := longTable j
  change (1+1260*j.val)%13≠0 → (1+1260*j.val)%17≠0 →
    (firstLeft (1+1260*j.val)=true ∨ longValid (1+1260*j.val) false=true) ∧
    (secondLeft (1+1260*j.val)=true ∨ longValid (1+1260*j.val) true=true) ∧
    (eitherLeft (1+1260*j.val)=true ↔ firstLeft (1+1260*j.val)=true ∧ secondLeft (1+1260*j.val)=true) at tab
  rw [idx] at tab
  obtain ⟨f,s,both⟩ := tab (by omega) (by omega)
  have sameF : firstLeft r=firstLeft n := by simp only [firstLeft,r13,r17]
  have sameS : secondLeft r=secondLeft n := by simp only [secondLeft,r13,r17]
  have sameE : eitherLeft r=eitherLeft n := by simp only [eitherLeft,r13,r17]
  have en : n=r+278460*(n/278460) := (Nat.mod_add_div n 278460).symm
  refine ⟨?_,?_,by simpa only [sameE,sameF,sameS] using both⟩
  · rcases f with h|h
    · exact Or.inl (by simpa only [sameF] using h)
    · exact Or.inr (liftLong h _ en)
  · rcases s with h|h
    · exact Or.inl (by simpa only [sameS] using h)
    · exact Or.inr (liftLong h _ en)

theorem prime_extra_wheel {p : ℕ} (hp : p.Prime) (root : p%1260=1) :
    (firstLeft p=true ∨ branch p 1) ∧ (secondLeft p=true ∨ branch p p) ∧
    (eitherLeft p=true ↔ firstLeft p=true ∧ secondLeft p=true) := by
  apply extra_wheel_progressions root
  · intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega
  · intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with e|e <;> omega

theorem first_iff_residual_primes :
    (∀ n : ℕ, 0<n → (branch n 1 ↔ ¬firstExceptions n)) ↔
    (∀ p : ℕ, p.Prime → p%1260=1 → firstLeft p=true → branch p 1) := by
  rw [first_iff_wheel_primes]
  constructor
  · exact fun h p hp b _ => h p hp b
  · intro h p hp b
    rcases (prime_extra_wheel hp b).1 with e|r
    · exact h p hp b e
    · exact r

theorem second_iff_residual_primes :
    (∀ n : ℕ, 0<n → (branch n n ↔ ¬∃ e : ℕ, n=5^e)) ↔
    (∀ p : ℕ, p.Prime → p%1260=1 → secondLeft p=true → branch p p) := by
  rw [second_iff_wheel_primes]
  constructor
  · exact fun h p hp b _ => h p hp b
  · intro h p hp b
    rcases (prime_extra_wheel hp b).2.1 with e|r
    · exact h p hp b e
    · exact r

theorem either_iff_residual_primes :
    (∀ n : ℕ, 0<n → (SierpinskiVaughan.weighted n ↔ n≠1 ∧ n≠5)) ↔
    (∀ p : ℕ, p.Prime → p%1260=1 → eitherLeft p=true → SierpinskiVaughan.weighted p) := by
  rw [either_iff_wheel_primes]
  constructor
  · exact fun h p hp b _ => h p hp b
  · intro h p hp b
    obtain ⟨first,second,both⟩ := prime_extra_wheel hp b
    rcases first with f|f
    · rcases second with s|s
      · exact h p hp b (both.mpr ⟨f,s⟩)
      · exact weighted_iff_branches.mpr (Or.inr s)
    · exact weighted_iff_branches.mpr (Or.inl f)

end SierpinskiPrimeWheel
