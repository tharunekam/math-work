import HomObstructionCore
import HomSupportKernel

open VegaC00Primitive
open VegaHomObstructions
namespace VegaHomOriginal
open private all_at from CyclicFibreKernel
set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev Witness := Nat × Nat × Nat
def obstructions : List Witness := [
  (479,2,941913616),
  (503,2,1478784528),
  (990,2,2218142065),
  (1014,1,371750037),
  (1525,1,121987752),
  (1599,2,891595024),
  (1662,2,1396873825),
  (1786,1,1178227095),
  (1847,2,2233772304),
  (1910,1,622437510),
  (1973,1,172528245),
  (2010,1,927564198),
  (2021,1,2253988007),
  (2022,0,2238261873),
  (2025,1,2253992103),
  (2026,1,2253992359),
  (2033,0,1484409184),
  (2034,1,1468678550),
  (2036,1,1788297861),
  (2040,0,1772570707),
  (2487,1,1079476658),
  (2623,1,559493300),
  (2686,1,311780276),
  (2743,0,1380677904),
  (2750,0,2484819762),
  (2782,1,1133994673),
  (2806,1,1412134545),
  (2810,1,397632916),
  (2871,1,559513780),
  (2934,0,559528036),
  (2997,1,1913362516),
  (2998,1,1236371282),
  (3045,2,629651808),
  (3046,1,2238297889),
  (3049,2,898087264),
  (3050,2,898087265),
  (3509,0,74824322),
  (3765,1,632596848),
  (3769,3,1522087744),
  (3770,1,431269235),
  (3802,0,880392801),
  (3828,2,1184586354),
  (3832,1,1772598595),
  (4017,1,2242361664),
  (4018,2,1213962865),
  (4447,1,562442436),
  (4471,1,562450628),
  (4958,1,308843460),
  (4982,0,308857172),
  (5431,1,1082806722),
  (5463,0,2186061328),
  (5470,0,1679591986),
  (5493,1,2718721412),
  (5494,1,1679598978),
  (5557,0,78169938),
  (5589,1,683964064),
  (5593,3,2277915200),
  (5594,1,1632405411),
  (5617,1,1484441152),
  (5618,2,1213647473),
  (5726,1,1131057857),
  (5850,0,1131071857),
  (5974,1,2217519457),
  (5978,1,449026148),
  (5989,2,629975392),
  (5990,1,1486277153),
  (5993,2,898410848),
  (5994,2,898410849),
  (6100,2,1184418418),
  (6104,1,2524629059),
  (6455,3,92359858),
  (6750,3,962743473),
  (7013,2,629979488),
  (7014,1,1486277409),
  (7017,2,898414944),
  (7018,2,898414945),
  (7601,1,1484442432),
  (7602,2,1213975153),
  (7892,2,1184615026),
  (7896,1,2524629827)]

def repRow : Nat → Nat → Nat
  | 0, 0 => 192
  | 0, 1 => 160
  | 0, 2 => 80
  | 0, 3 => 48
  | 0, 4 => 140
  | 0, 5 => 74
  | 0, 6 => 37
  | 0, 7 => 19
  | 1, 0 => 192
  | 1, 1 => 48
  | 1, 2 => 168
  | 1, 3 => 84
  | 1, 4 => 138
  | 1, 5 => 70
  | 1, 6 => 41
  | 1, 7 => 21
  | 2, 0 => 224
  | 2, 1 => 208
  | 2, 2 => 168
  | 2, 3 => 84
  | 2, 4 => 42
  | 2, 5 => 21
  | 2, 6 => 11
  | 2, 7 => 7
  | 3, 0 => 136
  | 3, 1 => 68
  | 3, 2 => 34
  | 3, 3 => 17
  | 3, 4 => 104
  | 3, 5 => 148
  | 3, 6 => 146
  | 3, 7 => 97
  | _, _ => 0

def original (r : Witness) (i : Nat) : Nat := ((r.2.2/16^i)%16)%13

noncomputable def verified (r : Witness) : Bool := both (decide (r.2.1 < 4)) (every 8 (fun i =>
  both (bit r.1 (original r i)) (every 8 (fun j =>
    either (no (bit (repRow r.2.1 i) j)) (edge (original r i) (original r j))))))

private theorem proof0 : verified (479,2,941913616) = true := rfl
private theorem proof1 : verified (503,2,1478784528) = true := rfl
private theorem proof2 : verified (990,2,2218142065) = true := rfl
private theorem proof3 : verified (1014,1,371750037) = true := rfl
private theorem proof4 : verified (1525,1,121987752) = true := rfl
private theorem proof5 : verified (1599,2,891595024) = true := rfl
private theorem proof6 : verified (1662,2,1396873825) = true := rfl
private theorem proof7 : verified (1786,1,1178227095) = true := rfl
private theorem proof8 : verified (1847,2,2233772304) = true := rfl
private theorem proof9 : verified (1910,1,622437510) = true := rfl
private theorem proof10 : verified (1973,1,172528245) = true := rfl
private theorem proof11 : verified (2010,1,927564198) = true := rfl
private theorem proof12 : verified (2021,1,2253988007) = true := rfl
private theorem proof13 : verified (2022,0,2238261873) = true := rfl
private theorem proof14 : verified (2025,1,2253992103) = true := rfl
private theorem proof15 : verified (2026,1,2253992359) = true := rfl
private theorem proof16 : verified (2033,0,1484409184) = true := rfl
private theorem proof17 : verified (2034,1,1468678550) = true := rfl
private theorem proof18 : verified (2036,1,1788297861) = true := rfl
private theorem proof19 : verified (2040,0,1772570707) = true := rfl
private theorem proof20 : verified (2487,1,1079476658) = true := rfl
private theorem proof21 : verified (2623,1,559493300) = true := rfl
private theorem proof22 : verified (2686,1,311780276) = true := rfl
private theorem proof23 : verified (2743,0,1380677904) = true := rfl
private theorem proof24 : verified (2750,0,2484819762) = true := rfl
private theorem proof25 : verified (2782,1,1133994673) = true := rfl
private theorem proof26 : verified (2806,1,1412134545) = true := rfl
private theorem proof27 : verified (2810,1,397632916) = true := rfl
private theorem proof28 : verified (2871,1,559513780) = true := rfl
private theorem proof29 : verified (2934,0,559528036) = true := rfl
private theorem proof30 : verified (2997,1,1913362516) = true := rfl
private theorem proof31 : verified (2998,1,1236371282) = true := rfl
private theorem proof32 : verified (3045,2,629651808) = true := rfl
private theorem proof33 : verified (3046,1,2238297889) = true := rfl
private theorem proof34 : verified (3049,2,898087264) = true := rfl
private theorem proof35 : verified (3050,2,898087265) = true := rfl
private theorem proof36 : verified (3509,0,74824322) = true := rfl
private theorem proof37 : verified (3765,1,632596848) = true := rfl
private theorem proof38 : verified (3769,3,1522087744) = true := rfl
private theorem proof39 : verified (3770,1,431269235) = true := rfl
private theorem proof40 : verified (3802,0,880392801) = true := rfl
private theorem proof41 : verified (3828,2,1184586354) = true := rfl
private theorem proof42 : verified (3832,1,1772598595) = true := rfl
private theorem proof43 : verified (4017,1,2242361664) = true := rfl
private theorem proof44 : verified (4018,2,1213962865) = true := rfl
private theorem proof45 : verified (4447,1,562442436) = true := rfl
private theorem proof46 : verified (4471,1,562450628) = true := rfl
private theorem proof47 : verified (4958,1,308843460) = true := rfl
private theorem proof48 : verified (4982,0,308857172) = true := rfl
private theorem proof49 : verified (5431,1,1082806722) = true := rfl
private theorem proof50 : verified (5463,0,2186061328) = true := rfl
private theorem proof51 : verified (5470,0,1679591986) = true := rfl
private theorem proof52 : verified (5493,1,2718721412) = true := rfl
private theorem proof53 : verified (5494,1,1679598978) = true := rfl
private theorem proof54 : verified (5557,0,78169938) = true := rfl
private theorem proof55 : verified (5589,1,683964064) = true := rfl
private theorem proof56 : verified (5593,3,2277915200) = true := rfl
private theorem proof57 : verified (5594,1,1632405411) = true := rfl
private theorem proof58 : verified (5617,1,1484441152) = true := rfl
private theorem proof59 : verified (5618,2,1213647473) = true := rfl
private theorem proof60 : verified (5726,1,1131057857) = true := rfl
private theorem proof61 : verified (5850,0,1131071857) = true := rfl
private theorem proof62 : verified (5974,1,2217519457) = true := rfl
private theorem proof63 : verified (5978,1,449026148) = true := rfl
private theorem proof64 : verified (5989,2,629975392) = true := rfl
private theorem proof65 : verified (5990,1,1486277153) = true := rfl
private theorem proof66 : verified (5993,2,898410848) = true := rfl
private theorem proof67 : verified (5994,2,898410849) = true := rfl
private theorem proof68 : verified (6100,2,1184418418) = true := rfl
private theorem proof69 : verified (6104,1,2524629059) = true := rfl
private theorem proof70 : verified (6455,3,92359858) = true := rfl
private theorem proof71 : verified (6750,3,962743473) = true := rfl
private theorem proof72 : verified (7013,2,629979488) = true := rfl
private theorem proof73 : verified (7014,1,1486277409) = true := rfl
private theorem proof74 : verified (7017,2,898414944) = true := rfl
private theorem proof75 : verified (7018,2,898414945) = true := rfl
private theorem proof76 : verified (7601,1,1484442432) = true := rfl
private theorem proof77 : verified (7602,2,1213975153) = true := rfl
private theorem proof78 : verified (7892,2,1184615026) = true := rfl
private theorem proof79 : verified (7896,1,2524629827) = true := rfl

private theorem all_verified : obstructions.all verified = true := by
  simp only [obstructions,List.all_cons,List.all_nil,Bool.true_and,proof0,proof1,proof2,proof3,proof4,proof5,proof6,proof7,proof8,proof9,proof10,proof11,proof12,proof13,proof14,proof15,proof16,proof17,proof18,proof19,proof20,proof21,proof22,proof23,proof24,proof25,proof26,proof27,proof28,proof29,proof30,proof31,proof32,proof33,proof34,proof35,proof36,proof37,proof38,proof39,proof40,proof41,proof42,proof43,proof44,proof45,proof46,proof47,proof48,proof49,proof50,proof51,proof52,proof53,proof54,proof55,proof56,proof57,proof58,proof59,proof60,proof61,proof62,proof63,proof64,proof65,proof66,proof67,proof68,proof69,proof70,proof71,proof72,proof73,proof74,proof75,proof76,proof77,proof78,proof79]

private theorem split {a b : Bool} (h : both a b=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all [both]

private def vtx (r : Witness) (i : Fin 8) : Fin 13 :=
  ⟨original r i.val,Nat.mod_lt _ (by decide)⟩

def Maps (s : Nat) (g : Fin 13 → Fin 5) : Prop := ∀ i j : Fin 13,
  bit s i.val=true → bit s j.val=true → edge i.val j.val=true → adjacent (g i) (g j)

/-- No coloring of any of the eighty listed original supports preserves edges
to the five-cycle. The four small forbidden colorings are proved separately. -/
theorem no_original_map {r : Witness} (mem : r∈obstructions) (g : Fin 13 → Fin 5) :
    ¬ Maps r.1 g := by
  intro hg
  have valid := List.all_eq_true.mp all_verified r mem
  have hk : r.2.1 < 4 := of_decide_eq_true (split valid).1
  have checked := (split valid).2
  have line (i : Fin 8) := split (all_at 8 _ checked i.val i.isLt)
  have localEdge (i j : Fin 8) (h : bit (repRow r.2.1 i.val) j.val=true) :
      adjacent (g (vtx r i)) (g (vtx r j)) := by
    have fact := all_at 8 _ (line i).2 j.val j.isLt
    have e : edge (original r i.val) (original r j.val)=true := by
      simpa only [h,no,either] using fact
    exact hg _ _ (line i).1 (line j).1 e
  have cases4 : r.2.1=0 ∨ r.2.1=1 ∨ r.2.1=2 ∨ r.2.1=3 := by omega
  rcases cases4 with h | h | h | h
  · apply impossible0 (fun k => g (vtx r k))
    · exact localEdge 0 6 (by rw [h] <;> decide)
    · exact localEdge 0 7 (by rw [h] <;> decide)
    · exact localEdge 1 5 (by rw [h] <;> decide)
    · exact localEdge 1 7 (by rw [h] <;> decide)
    · exact localEdge 2 4 (by rw [h] <;> decide)
    · exact localEdge 2 6 (by rw [h] <;> decide)
    · exact localEdge 3 4 (by rw [h] <;> decide)
    · exact localEdge 3 5 (by rw [h] <;> decide)
    · exact localEdge 4 7 (by rw [h] <;> decide)
    · exact localEdge 5 6 (by rw [h] <;> decide)
  · apply impossible1 (fun k => g (vtx r k))
    · exact localEdge 0 6 (by rw [h] <;> decide)
    · exact localEdge 0 7 (by rw [h] <;> decide)
    · exact localEdge 1 4 (by rw [h] <;> decide)
    · exact localEdge 1 5 (by rw [h] <;> decide)
    · exact localEdge 2 3 (by rw [h] <;> decide)
    · exact localEdge 2 5 (by rw [h] <;> decide)
    · exact localEdge 2 7 (by rw [h] <;> decide)
    · exact localEdge 3 4 (by rw [h] <;> decide)
    · exact localEdge 3 6 (by rw [h] <;> decide)
    · exact localEdge 4 7 (by rw [h] <;> decide)
    · exact localEdge 5 6 (by rw [h] <;> decide)
  · apply impossible2 (fun k => g (vtx r k))
    · exact localEdge 0 5 (by rw [h] <;> decide)
    · exact localEdge 0 6 (by rw [h] <;> decide)
    · exact localEdge 0 7 (by rw [h] <;> decide)
    · exact localEdge 1 4 (by rw [h] <;> decide)
    · exact localEdge 1 6 (by rw [h] <;> decide)
    · exact localEdge 1 7 (by rw [h] <;> decide)
    · exact localEdge 2 3 (by rw [h] <;> decide)
    · exact localEdge 2 5 (by rw [h] <;> decide)
    · exact localEdge 2 7 (by rw [h] <;> decide)
    · exact localEdge 3 4 (by rw [h] <;> decide)
    · exact localEdge 3 6 (by rw [h] <;> decide)
    · exact localEdge 4 5 (by rw [h] <;> decide)
  · apply impossible3 (fun k => g (vtx r k))
    · exact localEdge 0 3 (by rw [h] <;> decide)
    · exact localEdge 0 7 (by rw [h] <;> decide)
    · exact localEdge 1 2 (by rw [h] <;> decide)
    · exact localEdge 1 6 (by rw [h] <;> decide)
    · exact localEdge 2 5 (by rw [h] <;> decide)
    · exact localEdge 3 4 (by rw [h] <;> decide)
    · exact localEdge 4 5 (by rw [h] <;> decide)
    · exact localEdge 4 6 (by rw [h] <;> decide)
    · exact localEdge 5 7 (by rw [h] <;> decide)
    · exact localEdge 6 7 (by rw [h] <;> decide)

end VegaHomOriginal
#print axioms VegaHomOriginal.no_original_map
