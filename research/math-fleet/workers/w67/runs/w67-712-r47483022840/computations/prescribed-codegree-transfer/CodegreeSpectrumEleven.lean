import FleetHelpers.CodegreeSpectrumTen
import FleetHelpers.MarkedDeletionSum
import FleetHelpers.OrderEleven

namespace FleetHelpers.CodegreeSpectrumEleven
open Finset
open FleetHelpers
open FleetHelpers.PairStarRestoration
open FleetHelpers.PrescribedCodegreeTen
open FleetHelpers.RelabelFiniteFamily
open FleetHelpers.FinsetPhysicalModel
open FleetHelpers.MaxEightLink
open FleetHelpers.MarkedDeletionSum

theorem arbitraryTen (F : Finset (Finset (Fin 10))) (a b : Fin 10) (ab : a≠b)
    (u : F.IsUniform 3) (free : ¬F.ContainsCompleteHypergraph 3 4) :
    F.card≤CodegreeSpectrumTen.maximum (coedges F a b).card := by
  classical
  obtain ⟨p,pa,pb⟩ := orderPair a b ab
  let f := p.toEmbedding
  let H := liftFamily f F
  have ran (v : Fin 10) : v∈(univ : Finset (Fin 10)) ↔ ∃ i,f i=v :=
    ⟨fun _ => ⟨p.symm v,p.apply_symm_apply v⟩,fun _ => mem_univ _⟩
  have image : H.image (fun T => T.map f)=F := by simpa [H] using mapped f F univ u ran
  have cards := congrArg Finset.card image
  rw [card_image_of_injective _ (mapInjective f)] at cards
  have eq := mapCodegree f H 0 1
  rw [image] at eq
  change (coedges H 0 1).card=(coedges F (p 0) (p 1)).card at eq
  rw [pa,pb] at eq
  have hu : H.IsUniform 3 := fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2
  have sub : H⊆(univ : Finset (Fin 10)).powersetCard 3 := fun _ ht =>
    mem_powersetCard.mpr ⟨subset_univ _,hu _ ht⟩
  have lower : H.card≤prescribed (coedges F a b).card :=
    Finset.le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,safePull f F free,eq⟩)
  rwa [cards,CodegreeSpectrumTen.all] at lower

abbrev Family11 := Finset (Finset (Fin 11))

noncomputable def prescribed11 (c : Nat) : Nat := Hypergraph.extremalNumber 11 3 (fun F =>
  ¬F.ContainsCompleteHypergraph 3 4 ∧ (coedges F (0 : Fin 11) 1).card=c)

def value : Nat → Nat
  | 0 => 99 | 1 => 100 | 2 => 101 | 3 => 102 | 4 => 102 | 5 => 102 | 6 => 102
  | 7 => 102 | 8 => 101 | 9 => 99 | _ => 0

theorem upper (cap : Hypergraph.cliqueExtremalNumber 11 3 4≤102) (c : Nat) : prescribed11 c≤value c := by
  classical
  unfold prescribed11 Hypergraph.extremalNumber
  apply sup_le
  intro F hf
  obtain ⟨allowed,safe,count⟩ := mem_filter.mp hf
  have u : F.IsUniform 3 := fun _ hT => (mem_powersetCard.mp ((mem_powerset.mp allowed) hT)).2
  have size := (belowExtremal F u safe).trans cap
  have deleted := markedSum (n:=10) F 0 1 (by decide) u safe c 75 CodegreeSpectrumTen.maximum count
    (fun G ug fg => (belowExtremal G ug fg).trans FleetHelpers.extremal_ten_upper) arbitraryTen
  have E := thirdCard F u (0 : Fin 11) 1 (by decide)
  have sub : third F 0 1⊆(univ : Finset (Fin 11))\{0,1} := by
    intro v hv
    have neq := (mem_filter.mp hv).2
    exact mem_sdiff.mpr ⟨mem_univ _,by simp [neq.1,neq.2.1]⟩
  have bound := card_le_card sub
  have nine : ((univ : Finset (Fin 11))\{0,1}).card=9 := by decide
  rw [nine,E,count] at bound
  interval_cases c <;> norm_num [value,CodegreeSpectrumTen.maximum] at deleted ⊢ <;> omega

def witnessWords : Nat → List Nat
  | 0 => [21,22,25,26,28,37,38,41,42,44,69,70,73,74,76,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,769,770,772,776,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1281,1282,1284,1288,1537,1538,1540,1544]
  | 1 => [19,21,22,25,26,28,37,38,41,42,44,69,70,73,74,76,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,769,770,772,776,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1281,1282,1284,1288,1537,1538,1540,1544]
  | 2 => [19,21,22,25,26,28,35,37,38,41,42,44,69,70,73,74,76,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,769,770,772,776,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1281,1282,1284,1288,1537,1538,1540,1544]
  | 3 => [19,21,22,25,26,28,35,37,38,41,42,44,67,69,70,73,74,76,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,769,770,772,776,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1281,1282,1284,1288,1537,1538,1540,1544]
  | 4 => [11,13,14,19,21,22,25,35,37,42,44,50,52,56,69,70,73,74,81,82,100,104,112,137,138,140,145,146,148,161,168,176,193,194,196,224,259,261,262,268,276,280,290,292,324,328,336,385,386,392,400,416,448,517,518,521,522,529,530,548,552,560,577,578,608,644,648,656,704,769,770,776,784,800,832,1033,1034,1036,1041,1042,1044,1057,1064,1072,1089,1090,1092,1120,1160,1168,1216,1281,1282,1288,1296,1312,1344,1537,1538,1540,1568,1664]
  | 5 => [19,21,22,25,26,28,35,37,38,41,42,44,49,67,69,73,82,84,88,98,100,104,112,131,133,134,138,140,145,152,161,168,194,196,208,224,259,261,265,266,268,274,276,290,292,304,322,324,328,386,388,400,416,517,518,524,529,530,536,545,546,552,580,592,608,641,642,648,704,769,776,784,800,832,896,1041,1042,1044,1048,1057,1058,1060,1064,1089,1104,1120,1153,1154,1156,1160,1216,1281,1288,1296,1312,1344,1408,1537,1538,1540,1544,1600]
  | 6 => [11,13,14,19,21,22,25,35,37,42,44,50,52,56,67,70,73,76,81,84,98,104,112,137,138,140,145,146,148,161,168,176,193,194,196,224,259,261,262,266,274,280,290,292,322,328,336,385,388,392,400,416,448,515,518,521,524,529,532,546,552,560,577,580,608,642,648,656,704,769,772,776,784,800,832,1033,1034,1036,1041,1042,1044,1057,1064,1072,1089,1090,1092,1120,1160,1168,1216,1281,1284,1288,1296,1312,1344,1537,1538,1540,1568,1664]
  | 7 => [7,11,14,19,21,25,28,37,38,41,42,50,52,56,67,69,74,76,81,88,98,100,112,131,134,138,145,148,152,161,162,176,193,196,200,224,261,262,265,268,274,276,292,296,322,324,336,385,386,392,400,416,448,515,517,522,524,529,536,546,548,560,577,584,608,642,644,656,704,769,770,776,784,800,832,1027,1030,1034,1041,1044,1048,1057,1058,1072,1089,1092,1096,1120,1154,1168,1216,1281,1282,1288,1296,1312,1344,1537,1540,1544,1568,1664]
  | 8 => [7,11,14,19,22,26,35,37,41,44,49,52,56,67,69,73,76,81,84,88,98,100,131,133,138,140,146,148,161,168,176,193,200,208,224,261,262,265,268,273,274,280,290,292,304,322,324,336,385,386,392,416,448,515,517,522,524,529,532,536,545,552,577,584,608,641,648,656,769,770,776,800,832,1027,1030,1034,1042,1057,1060,1064,1072,1090,1092,1096,1104,1154,1156,1184,1216,1281,1284,1288,1296,1408,1538,1540,1552,1568,1600,1664,1792]
  | 9 => [7,11,13,19,22,26,35,38,42,44,49,52,56,67,70,74,76,81,84,88,97,100,131,134,137,140,145,148,162,168,176,194,200,208,224,259,262,265,268,274,280,289,292,304,321,324,336,386,392,416,448,515,518,522,530,545,548,552,560,577,580,584,592,641,644,672,704,769,772,776,784,896,1027,1030,1033,1036,1041,1044,1048,1058,1064,1090,1096,1120,1154,1160,1168,1281,1284,1296,1312,1344,1408,1537,1540,1552,1568,1600,1664]
  | _ => []

def witness (c : Nat) : Family11 := ((witnessWords c).map (decode 11)).toFinset

set_option maxHeartbeats 300000000
set_option maxRecDepth 100000
theorem checked : ∀ c : Fin 10, (∀ T∈witness c.val,T.card=3) ∧ (witness c.val).card=value c.val ∧
    (coedges (witness c.val) 0 1).card=c.val ∧
    (∀ Q∈(univ : Finset (Fin 11)).powersetCard 4,¬Q.powersetCard 3⊆witness c.val) := by decide +kernel

theorem exactWithOrdinaryCap (cap : Hypergraph.cliqueExtremalNumber 11 3 4≤102) (c : Nat) :
    prescribed11 c=value c := by
  apply Nat.le_antisymm (upper cap c)
  by_cases feasible : c<10
  · have w := checked ⟨c,feasible⟩
    classical
    have safe : ¬(witness c).ContainsCompleteHypergraph 3 4 := by
      rintro ⟨Q,hQ,sub⟩
      exact w.2.2.2 Q (mem_powersetCard.mpr ⟨subset_univ _,hQ⟩) sub
    have sub : witness c ⊆ (univ : Finset (Fin 11)).powersetCard 3 :=
      fun _ ht => mem_powersetCard.mpr ⟨subset_univ _,w.1 _ ht⟩
    unfold prescribed11 Hypergraph.extremalNumber
    rw [←w.2.1]
    exact le_sup (f:=Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr sub,safe,w.2.2.1⟩)
  · have step : c=(c-10)+10 := by omega
    rw [step]
    exact Nat.zero_le _

theorem all (c : Nat) : prescribed11 c=value c := exactWithOrdinaryCap FleetHelpers.extremal_eleven_upper c

#print axioms all
#print axioms arbitraryTen
#print axioms upper
#print axioms checked
#print axioms exactWithOrdinaryCap
end FleetHelpers.CodegreeSpectrumEleven
