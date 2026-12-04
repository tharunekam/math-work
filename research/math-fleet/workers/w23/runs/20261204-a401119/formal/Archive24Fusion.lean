import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.Remainder24
import FleetResearch.W23.A401119.ArchivedRows24
import Mathlib

/-! Exact integer correspondence between the 361 normalized CRT representatives
and w10's released degree-24 rows, in their original order. For each failed
exponent this table stores a representative and rotation index, not any new
field search. Its respective rows certify either a Frobenius shift or an
inverse Frobenius shift. The final theorem explicitly takes the full original
witness table replay as a premise, for discharge by the certificate module. -/

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def archived24Codes : List (ℕ × ℕ) :=
  [(3590144,11),
   (1044224,8),
   (6593534,10),
   (11665484,17),
   (2347019,4),
   (8393579,23),
   (49724,2),
   (248624,4),
   (5400134,15),
   (1223234,13),
   (2277404,14),
   (1442024,17),
   (6931664,4),
   (3242069,1),
   (69614,1),
   (2088449,9),
   (39779,0),
   (328184,3),
   (1362464,5),
   (1998944,15),
   (15981614,6),
   (8811269,3),
   (208844,2),
   (556919,14),
   (109394,1),
   (885104,4),
   (487304,3),
   (8353799,11),
   (5081894,12),
   (4226624,6),
   (14271074,11),
   (9815714,10),
   (4455359,9),
   (4107284,8),
   (12530699,7),
   (10442249,6),
   (7866494,19),
   (3689594,4),
   (7588034,3),
   (1322684,2),
   (6056504,1),
   (954719,14),
   (4783544,15),
   (9954944,7),
   (4634369,8),
   (5499584,6),
   (11804714,13),
   (6523919,8),
   (527084,19),
   (4216679,22),
   (188954,1),
   (12500864,7),
   (537029,21),
   (3271904,5),
   (9726209,8),
   (9447749,12),
   (6454304,9),
   (258569,6),
   (6305129,21),
   (14947334,10),
   (119339,0),
   (5131619,18),
   (2138174,13),
   (2625479,19),
   (2158064,4),
   (815489,7),
   (139229,0),
   (3520529,11),
   (2923829,16),
   (7150454,10),
   (3321629,7),
   (1790099,4),
   (5966999,1),
   (606644,2),
   (2476304,4),
   (2406689,15),
   (1720484,14),
   (13763879,17),
   (1710539,1),
   (348074,1),
   (6265349,9),
   (179009,0),
   (5817824,5),
   (1014389,12),
   (7080839,18),
   (6315074,21),
   (765764,2),
   (387854,1),
   (3112784,4),
   (1601144,3),
   (8284184,11),
   (11625704,12),
   (13137344,6),
   (8841104,11),
   (4037669,10),
   (8005724,9),
   (12043394,8),
   (4594589,7),
   (3411134,18),
   (6822269,19),
   (13505309,4),
   (9606869,3),
   (4246514,22),
   (3063059,1),
   (3182399,15),
   (7170344,17),
   (6722819,8),
   (8771489,18),
   (1093949,11),
   (7428914,8),
   (16260074,19),
   (467414,1),
   (13545089,7),
   (1919384,3),
   (3202289,19),
   (4564754,16),
   (11735099,12),
   (5549309,9),
   (8125064,6),
   (2128229,21),
   (1859714,13),
   (1581254,19),
   (6096284,2),
   (1084004,2),
   (4385744,4),
   (278459,0),
   (3043169,13),
   (10830104,14),
   (2754764,17),
   (5260904,20),
   (676259,1),
   (1163564,2),
   (4703984,4),
   (9716264,13),
   (7418969,7),
   (7359299,20),
   (1292849,1),
   (626534,1),
   (318239,0),
   (2555864,3),
   (10273184,5),
   (2068559,12),
   (16548479,15),
   (666314,1),
   (5340464,4),
   (2714984,3),
   (5290739,13),
   (10203569,19),
   (10024559,12),
   (5270849,6),
   (3759209,11),
   (7657649,10),
   (417689,9),
   (904994,8),
   (5638814,17),
   (7239959,6),
   (5778044,19),
   (1531529,4),
   (6334964,21),
   (2436524,1),
   (7697429,10),
   (2834324,15),
   (6543809,6),
   (15215849,19),
   (4286294,22),
   (745874,1),
   (1929329,17),
   (3033224,3),
   (12182624,5),
   (13893164,16),
   (10004669,12),
   (3938219,18),
   (3600089,3),
   (397799,0),
   (9089729,6),
   (2615534,2),
   (1640924,2),
   (2197844,17),
   (3381299,11),
   (7309574,8),
   (11257739,7),
   (3172454,20),
   (8602424,23),
   (4435469,9),
   (1153619,13),
   (4853159,17),
   (8612369,23),
   (10720709,15),
   (457469,0),
   (3669704,3),
   (7836659,9),
   (2267459,6),
   (10412414,3),
   (1879604,2),
   (1501694,20),
   (3828824,3),
   (8144954,11),
   (4495139,19),
   (4316129,12),
   (11764934,10),
   (6195734,9),
   (8980334,16),
   (1183454,17),
   (2366909,18),
   (2297294,5),
   (1253069,4),
   (10283129,14),
   (1432079,9),
   (10899719,8),
   (11416859,18),
   (10969334,13),
   (3868604,16),
   (1024334,1),
   (4147064,3),
   (11456639,12),
   (1988999,17),
   (3311684,11),
   (10621259,17),
   (8672039,23),
   (9159344,4),
   (2018834,9),
   (596699,0),
   (14320799,15),
   (8075339,11),
   (11695319,11),
   (5847659,6),
   (7379189,20),
   (3898439,3),
   (12391469,2),
   (7627814,10),
   (5608979,9),
   (3480749,17),
   (4992389,11),
   (4505084,5),
   (4355909,22),
   (5758154,12),
   (6374744,21),
   (1849769,14),
   (13197014,5),
   (4365854,22),
   (6126119,20),
   (696149,0),
   (5012279,16),
   (6165899,17),
   (8821214,4),
   (8741654,23),
   (5330519,15),
   (1461914,1),
   (735929,0),
   (5897384,3),
   (3460859,19),
   (1650869,12),
   (13206959,15),
   (2784599,22),
   (5191289,19),
   (1392299,12),
   (15245684,13),
   (12948389,10),
   (9258794,9),
   (4524974,16),
   (9049949,17),
   (1113839,5),
   (4873049,3),
   (2575754,17),
   (16190459,16),
   (10213514,5),
   (12162734,2),
   (11178179,12),
   (5539364,15),
   (2506139,20),
   (835379,0),
   (5708429,16),
   (13346189,4),
   (10979279,20),
   (7488584,13),
   (8264294,17),
   (10482029,4),
   (1740374,1),
   (10372634,9),
   (875159,0),
   (1511639,12),
   (974609,22),
   (3968054,10),
   (1780154,1),
   (2545919,19),
   (7796879,12),
   (10859939,10),
   (9537254,15),
   (5151509,2),
   (4425524,22),
   (4664204,19),
   (6802379,3),
   (3739319,16),
   (15842384,4),
   (9507419,10),
   (3808934,17),
   (13266629,4),
   (2058614,1),
   (2227679,21),
   (13753934,7),
   (1949219,9),
   (1233179,12),
   (2337074,1),
   (4087394,5),
   (2416634,1),
   (4077449,7),
   (9656594,8),
   (6444359,21),
   (14310854,14),
   (3530474,18),
   (14658929,11),
   (2963609,11),
   (5121674,17),
   (5062004,2),
   (13823549,10),
   (7279739,7),
   (2685149,4),
   (2764709,19),
   (1809989,6),
   (8333909,11),
   (8055449,2),
   (2695094,1),
   (6245459,10),
   (2824379,8),
   (5429969,4),
   (2973554,20),
   (6235514,13),
   (12361634,10),
   (2854214,1),
   (7637759,15),
   (7001279,19),
   (14529644,9),
   (16200404,6),
   (4574699,22),
   (1571309,22),
   (3252014,1),
   (5201234,12),
   (9228959,8),
   (12301964,7),
   (5887439,22),
   (5410079,15),
   (7070894,20),
   (3341519,13),
   (12232349,6),
   (4644314,22),
   (7289684,2),
   (3729374,1),
   (9586979,5),
   (8184734,13),
   (4017779,21),
   (4922774,16),
   (13783769,20),
   (4912829,22),
   (4007834,1),
   (2486249,3),
   (5569199,11),
   (5917274,7),
   (13276574,22),
   (3798989,10),
   (6026669,12)]

def archived24Assignments :=
  archived24Codes.zip archived24Failures

def archived24AssignmentValid
    (entry : (ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)) : Bool :=
  let r := entry.1.1
  let j := entry.1.2
  let d := entry.2.1
  decide (r≠0 ∧ d≠0 ∧ j<24 ∧ (r = (2^j*d)%16777215 ∨ (r*d)%16777215 = 2^j))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem archived24_assignment_table : archived24Assignments.all archived24AssignmentValid=true := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 4000000 in
theorem archived24_assignment_cover : crt24PairRepresentatives =
    insert 16777214 ((archived24Assignments.map (fun v => v.1.1)).toFinset) := by
  decide +kernel

theorem twenty_four_symmetry_preserves_du {d r j : ℕ} (hd : d ≠ 0) (hr : r ≠ 0) (hj : j < 24)
    (h : d = (2^j*r)%16777215 ∨ (d*r)%16777215 = 2^j) : diffUnif 24 d = diffUnif 24 r := by
  rcases h with h | h
  · rw [h] at hd ⊢
    exact diffUnif_shift_mod 24 r j (by decide) hr hd
  · have hs : j + (24-j) = 24 := by omega
    have hp : (d*(2^(24-j)*r))%16777215 = 1 := by
      calc
        (d*(2^(24-j)*r))%16777215 = ((d*r)*2^(24-j))%16777215 := by ac_rfl
        _ = (((d*r)%16777215)*2^(24-j))%16777215 := (Nat.mod_mul_mod _ _ _).symm
        _ = 1 := by rw [h, ←pow_add, hs]; decide
    exact (diffUnif_eq_of_mod_inverse 24 d (2^(24-j)*r) (by decide) hd
      (Nat.mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hr) hp).trans
        (diffUnif_frobenius 24 r (24-j))


theorem archived24_only_passing_rep
    (hrows : archived24Failures.all archived24RowCheck = true)
    {r : ℕ} (hr : r∈crt24PairRepresentatives) (hu : diffUnif 24 r=4) : r=16777214 := by
  rw [archived24_assignment_cover] at hr
  rcases Finset.mem_insert.mp hr with hr|hr
  · exact hr
  · obtain ⟨v,hv,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    rcases v with ⟨⟨rr,j⟩, d,cl,b,x,y,z⟩
    change rr=r at he
    subst rr
    have hw := (List.of_mem_zip (show ((r,j),(d,cl,b,x,y,z))∈archived24Codes.zip archived24Failures
      from hv)).2
    have wa := List.all_eq_true.mp hrows (d,cl,b,x,y,z) hw
    have hdu := packed24_collision_six (d:=d) (b:=b) (xs:=[x,y,z]) wa
    have hh := List.all_eq_true.mp archived24_assignment_table ((r,j),(d,cl,b,x,y,z)) hv
    simp only [archived24AssignmentValid, decide_eq_true_eq] at hh
    obtain ⟨hr0,hd0,hj,hm⟩ := hh
    have heq := twenty_four_symmetry_preserves_du hr0 hd0 hj hm
    omega

theorem dimension_twenty_four_of_archive (hrows : archived24Failures.all archived24RowCheck = true) :
    a 24 = 1 := by
  classical
  apply le_antisymm _ (one_le_a (by decide) (by decide))
  let S := ((Finset.Icc 1 (2^24-2)).filter
    (fun d => Nat.gcd d (2^24-1)=1 ∧ diffUnif 24 d=4)).image (orbit 24)
  have hs : S ⊆ {orbit 24 16777214} := by
    intro w hw
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨e,he,r,hr,her,hu⟩ := admissible_at_twenty_four_has_pair_representative hd
    have hr' := archived24_only_passing_rep hrows hr hu
    subst r
    have hn : e<16777215 := by
      have h := (Finset.mem_Icc.mp (orbit_member_Icc (by decide : 2 ≤ 24)
        (Finset.mem_filter.mp hd).2.1 he)).2
      change e≤16777214 at h
      omega
    have ee : e=16777214 := by
      rcases her with heq|hp
      · exact heq
      · have hm : Nat.ModEq 16777215 (e*16777214) (16777214*16777214) := hp
        have hcan := Nat.ModEq.cancel_right_of_coprime
          (by decide : Nat.gcd 16777215 16777214=1) hm
        exact hcan.eq_of_lt_of_lt hn (by decide)
    exact Finset.mem_singleton.mpr ((orbit_eq_of_mem (by decide : 0<24) he).symm.trans
      (congrArg (orbit 24) ee))
  change S.card≤1
  simpa only [Finset.card_singleton] using Finset.card_le_card hs

end MathFleet.W23.A401119
