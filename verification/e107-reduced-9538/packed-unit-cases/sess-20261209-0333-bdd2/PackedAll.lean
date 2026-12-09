import PackedWitness000
import PackedWitness001
import PackedWitness002
import PackedWitness003
import PackedWitness004
import PackedWitness005
import PackedWitness006
import PackedWitness007
import PackedWitness008
import PackedWitness009
import PackedWitness010
import PackedWitness011
import PackedWitness012
import PackedWitness013
import PackedWitness014
import PackedWitness015
import PackedWitness016
import PackedWitness017
import PackedWitness018
import PackedWitness019
import PackedWitness020
import PackedWitness021
import PackedWitness022
import PackedWitness023
import PackedWitness024
import PackedWitness025
import PackedWitness026
import PackedWitness027
import PackedWitness028
import PackedWitness029
import PackedWitness030
import PackedWitness031
import PackedWitness032
import PackedWitness033
import PackedWitness034
import PackedWitness035
import PackedWitness036
import PackedWitness037
import PackedWitness038
import PackedWitness039
import PackedWitness040
import PackedWitness041
import PackedWitness042
import PackedWitness043
import PackedWitness044
import PackedWitness045
import PackedWitness046
import PackedWitness047
import PackedWitness048
import PackedWitness049
import PackedWitness050
import PackedWitness051
import PackedWitness052
import PackedWitness053
import PackedWitness054
import PackedWitness055
import PackedWitness056
import PackedWitness057
import PackedWitness058
import PackedWitness059
import PackedWitness060
import PackedWitness061
import PackedWitness062
import PackedWitness063
import PackedWitness064
import PackedWitness065
import PackedWitness066
import PackedWitness067
import PackedWitness068
import PackedWitness069
import PackedWitness070
import PackedWitness071
import PackedWitness072
import PackedWitness073
import PackedWitness074
import PackedWitness075
import PackedWitness076
import PackedWitness077
import PackedWitness078
import PackedWitness079
import PackedWitness080
import PackedWitness081
import PackedWitness082
import PackedWitness083
import PackedWitness084
import PackedWitness085
import PackedWitness086
import PackedWitness087
import PackedWitness088
import PackedWitness089
import PackedWitness090
import PackedWitness091
import PackedWitness092
import PackedWitness093
import PackedWitness094
import PackedWitness095
import PackedWitness096
import PackedWitness097
import PackedWitness098
import PackedWitness099
import PackedWitness100

namespace E107.PackedUnitCases
open Fleet107
private theorem witnesses_exact : zeroCases = [witness000, witness001, witness002, witness003, witness004, witness005, witness006, witness007, witness008, witness009, witness010, witness011, witness012, witness013, witness014, witness015, witness016, witness017, witness018, witness019, witness020, witness021, witness022, witness023, witness024, witness025, witness026, witness027, witness028, witness029, witness030, witness031, witness032, witness033, witness034, witness035, witness036, witness037, witness038, witness039, witness040, witness041, witness042, witness043, witness044, witness045, witness046, witness047, witness048, witness049, witness050, witness051, witness052, witness053, witness054, witness055, witness056, witness057, witness058, witness059, witness060, witness061, witness062, witness063, witness064, witness065, witness066, witness067, witness068, witness069, witness070, witness071, witness072, witness073, witness074, witness075, witness076, witness077, witness078, witness079, witness080, witness081, witness082, witness083, witness084, witness085, witness086, witness087, witness088, witness089, witness090, witness091, witness092, witness093, witness094, witness095, witness096, witness097, witness098, witness099, witness100] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem all_checked : zeroCases.length = 101 ∧
    zeroCases.all (fun c => decide (result c.word c.parents = empty)) = true := by
  constructor
  · rfl
  · rw [witnesses_exact]
    simp only [List.all_cons, List.all_nil, checked000, checked001, checked002, checked003, checked004, checked005, checked006, checked007, checked008, checked009, checked010, checked011, checked012, checked013, checked014, checked015, checked016, checked017, checked018, checked019, checked020, checked021, checked022, checked023, checked024, checked025, checked026, checked027, checked028, checked029, checked030, checked031, checked032, checked033, checked034, checked035, checked036, checked037, checked038, checked039, checked040, checked041, checked042, checked043, checked044, checked045, checked046, checked047, checked048, checked049, checked050, checked051, checked052, checked053, checked054, checked055, checked056, checked057, checked058, checked059, checked060, checked061, checked062, checked063, checked064, checked065, checked066, checked067, checked068, checked069, checked070, checked071, checked072, checked073, checked074, checked075, checked076, checked077, checked078, checked079, checked080, checked081, checked082, checked083, checked084, checked085, checked086, checked087, checked088, checked089, checked090, checked091, checked092, checked093, checked094, checked095, checked096, checked097, checked098, checked099, checked100, decide_true, Bool.and_self]

private theorem holds_unit {v : Nat → Bool} {w j : Nat} (h : v (unitIndex j) = w.testBit j) :
    (unitClause w j).Holds v := by
  cases bit : w.testBit j with
  | false => exact ⟨unitIndex j, Or.inr ⟨by simp [unitClause, bit], h.trans bit⟩⟩
  | true => exact ⟨unitIndex j, Or.inl ⟨by simp [unitClause, bit], h.trans bit⟩⟩

private theorem holds_tail {v : Nat → Bool} {get : Nat → Clause}
    (all : ∀ i, (get i).Holds v) (xs : List Nat) (a : Clause) (ha : a.Holds v) :
    (resolveTail get a xs).Holds v := by
  induction xs generalizing a with
  | nil => exact ha
  | cons i xs ih => exact ih _ (Clause.holds_resolve ha (all i))

theorem no_interpretation {c : Sample} (hc : c ∈ zeroCases) (v : Nat → Bool)
    (base : ∀ i, i < 9538 → (baseAt i).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = c.word.testBit j) : False := by
  have hd : ∀ i, (dbAt c.word i).Holds v := by
    intro i
    unfold dbAt
    split
    · exact base i (by assumption)
    · split
      · exact holds_unit (bits _ (by assumption))
      · exact holds_taut v
  have good : (result c.word c.parents).Holds v := by
    cases c.parents with
    | nil => exact holds_taut v
    | cons i xs => exact holds_tail hd xs _ (hd i)
  have chk := List.all_eq_true.mp all_checked.2 c hc
  have eq : result c.word c.parents = empty := of_decide_eq_true chk
  rw [eq] at good
  exact no_empty good

#print axioms all_checked
#print axioms no_interpretation
end E107.PackedUnitCases
