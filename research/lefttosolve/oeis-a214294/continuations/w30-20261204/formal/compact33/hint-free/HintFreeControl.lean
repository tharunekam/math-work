import Compact33

/-! A propagation proposal may be produced by arbitrary ordinary computation.
The accepted implication still follows from the independent kernel RUP checker
in the pinned Compact33 module. This small control performs a linear search
for each next useful clause. The full native benchmark uses watched literals. -/
namespace Packing33Pilot.Rup.HintFree
open Std.Sat

inductive Event where
  | clash (id : Nat)
  | unit (id : Nat) (lit : Lit)

def event (db : Nat → Clause) (s : Nat) : Nat → Nat → Option Event
  | _, 0 => none
  | i, k+1 =>
    match (db i).filter (fun l => !(s.testBit (bit l))) with
    | [] => some (.clash i)
    | [l] =>
      if s.testBit (bit (opposite l)) then event db s (i+1) k
      else some (.unit i l)
    | _::_::_ => event db s (i+1) k

def propose (db : Nat → Clause) (limit : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, s =>
    match event db s 0 limit with
    | none => []
    | some (.clash i) => [i]
    | some (.unit i l) => i :: propose db limit fuel (mark s (opposite l))

def verified (db : Nat → Clause) (limit fuel : Nat) : Bool :=
  let s := start (db limit)
  go db limit (propose db limit fuel s) s

theorem verified_sound {db : Nat → Clause} {i fuel : Nat} (ok : verified db i fuel = true)
    (v : Nat → Bool) (inputs : ∀ j < i, (db j).eval v = true) :
    (db i).eval v = true := by
  by_contra fail
  apply go_sound _ _ v inputs _ _ _ ok
  apply denied_start
  intro l hl eq
  exact fail (List.any_eq_true.mpr ⟨l,hl,by simpa using eq⟩)

def fromRows (rows : Array Clause) (i : Nat) : Clause := rows[i]?.getD []

/- Input source IDs in increasing order: 187688, 187745, 190061. -/
private def db213590 := fromRows #[
  [(3599,false),(3723,false)],
  [(3599,false),(3724,false)],
  [(3721,true),(3723,true),(3724,true),(4901,true)],
  [(3599,false),(3721,true),(4901,true)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays213590 : verified db213590 3 4 = true := by
  decide +kernel

/- Input source IDs in increasing order: 204924, 209083, 209088, 209093, 209094, 209095, 209097, 209098, 209107, 209113, 209119, 209122, 209123, 209203, 209280, 209308. -/
private def db209395 := fromRows #[
  [(515,true),(508,true),(513,true),(268,true),(382,true),(384,true),(389,true),(391,true),(260,true),(259,true),(505,true),(506,true),(510,true),(267,true),(514,true),(509,true)],
  [(515,false),(993,true)],
  [(508,false)],
  [(391,false)],
  [(384,false)],
  [(382,false)],
  [(267,false)],
  [(260,false)],
  [(389,false)],
  [(268,false)],
  [(259,false)],
  [(506,false)],
  [(505,false)],
  [(513,false),(993,true)],
  [(510,false)],
  [(509,false)],
  [(993,true),(514,true)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays209395 : verified db209395 16 17 = true := by
  decide +kernel

/- Input source IDs in increasing order: 197565, 197570, 197576, 197577, 197587, 197588, 197598, 197599, 197609, 197610, 197620, 197621, 197631, 197632, 197642, 197643, 197653, 197654, 197664, 197665, 197675, 197676, 197686, 197687, 197697, 197698, 197708, 197709, 197719, 197720, 197735, 197736, 197742, 197743, 197753, 197754, 197764, 197765, 197775, 197776, 197786, 197787, 197797, 197798, 197808, 197809, 197819, 197820, 197830, 197831, 197841, 197842, 197852, 197853, 197863, 197864, 197874, 197875, 197885, 197886, 197901, 197902, 197913, 213604. -/
private def db213735 := fromRows #[
  [(7773,false),(7778,true)],
  [(4837,false),(7773,false),(7779,true)],
  [(7778,false),(7783,true)],
  [(7779,false),(7784,true)],
  [(7783,false),(7788,true)],
  [(7784,false),(7789,true)],
  [(7788,false),(7793,true)],
  [(7789,false),(7794,true)],
  [(7793,false),(7798,true)],
  [(7794,false),(7799,true)],
  [(7798,false),(7803,true)],
  [(7799,false),(7804,true)],
  [(7803,false),(7808,true)],
  [(7804,false),(7809,true)],
  [(7808,false),(7813,true)],
  [(7809,false),(7814,true)],
  [(7813,false),(7818,true)],
  [(7814,false),(7819,true)],
  [(7818,false),(7823,true)],
  [(7819,false),(7824,true)],
  [(7823,false),(7828,true)],
  [(7824,false),(7829,true)],
  [(7828,false),(7833,true)],
  [(7829,false),(7834,true)],
  [(7833,false),(7838,true)],
  [(7834,false),(7839,true)],
  [(7838,false),(7843,true)],
  [(7839,false),(7844,true)],
  [(7843,false),(7848,true)],
  [(7844,false),(7849,true)],
  [(4869,false),(7848,false),(7854,true)],
  [(4869,false),(7849,false),(7855,true)],
  [(7854,false),(7859,true)],
  [(7855,false),(7860,true)],
  [(7859,false),(7864,true)],
  [(7860,false),(7865,true)],
  [(7864,false),(7869,true)],
  [(7865,false),(7870,true)],
  [(7869,false),(7874,true)],
  [(7870,false),(7875,true)],
  [(7874,false),(7879,true)],
  [(7875,false),(7880,true)],
  [(7879,false),(7884,true)],
  [(7880,false),(7885,true)],
  [(7884,false),(7889,true)],
  [(7885,false),(7890,true)],
  [(7889,false),(7894,true)],
  [(7890,false),(7895,true)],
  [(7894,false),(7899,true)],
  [(7895,false),(7900,true)],
  [(7899,false),(7904,true)],
  [(7900,false),(7905,true)],
  [(7904,false),(7909,true)],
  [(7905,false),(7910,true)],
  [(7909,false),(7914,true)],
  [(7910,false),(7915,true)],
  [(7914,false),(7919,true)],
  [(7915,false),(7920,true)],
  [(7919,false),(7924,true)],
  [(7920,false),(7925,true)],
  [(4901,false),(7924,false),(7930,true)],
  [(4901,false),(7925,false)],
  [(4902,false),(7930,false)],
  [(4869,false),(4901,false),(4837,true),(4902,true),(4868,true)],
  [(7773,false),(4901,false),(4868,true),(4869,false)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays213735 : verified db213735 64 65 = true := by
  decide +kernel

/- Input source IDs in increasing order: 117923, 124213, 124243, 124265, 130521, 130640, 130659, 130677, 130700, 130703, 130704, 136872, 137022, 137165, 137172, 143265, 149613, 195453, 195464, 195475, 195486, 195497, 195508, 195519, 195530, 195541, 195552, 195563, 195574, 195585, 195596, 195607, 195618, 195629, 195640, 195651, 195662, 195673, 195684, 195695, 195706, 195717, 195728, 195739, 195750, 195761, 195772, 195783, 195794, 195805, 195815, 195816, 195826, 195827, 195837, 195838, 195848, 195849, 195859, 195860, 195870, 195871, 195881, 195882, 195892, 195893, 195903, 195904, 195914, 195915, 195925, 195926, 195936, 195937, 195947, 195948, 195958, 195959, 195969, 195970, 195980, 195981, 195991, 195992, 196002, 196003, 196013, 196014, 196024, 196025, 196035, 196036, 196046, 196047, 196057, 196058, 196068, 196069, 196079, 196080, 196090, 196091, 196101, 196102, 196112, 196113, 196123, 196124, 196139, 196146, 196157, 196168, 196179, 196190, 196201, 196212, 196223, 196234, 196245, 196256, 196267, 196278, 196289, 196300, 213151, 213156, 232235, 234601. -/
private def db234602 := fromRows #[
  [(2481,false),(2487,false)],
  [(2359,false),(2487,false)],
  [(2363,false),(2487,false)],
  [(2487,false),(2605,false)],
  [(2481,true),(2483,true),(2484,true),(2605,true),(2607,true),(2729,true),(2730,true),(2731,true),(4571,true)],
  [(2482,false),(2487,false)],
  [(2483,false),(2487,false)],
  [(2484,false),(2487,false)],
  [(2487,false),(2608,false)],
  [(2487,false),(2729,false)],
  [(2487,false),(2730,false)],
  [(2605,true),(2607,true),(2608,true),(2729,true),(2731,true),(2853,true),(2854,true),(2855,true),(4604,true)],
  [(2607,false),(2857,false)],
  [(2853,false),(2857,false)],
  [(2854,false),(2857,false)],
  [(2731,false),(2857,false)],
  [(2855,false),(2857,false)],
  [(6813,false),(6818,true)],
  [(6818,false),(6823,true)],
  [(6823,false),(6828,true)],
  [(6828,false),(6833,true)],
  [(6833,false),(6838,true)],
  [(6838,false),(6843,true)],
  [(6843,false),(6848,true)],
  [(6848,false),(6853,true)],
  [(6853,false),(6858,true)],
  [(6858,false),(6863,true)],
  [(6863,false),(6868,true)],
  [(6868,false),(6873,true)],
  [(6873,false),(6878,true)],
  [(6878,false),(6883,true)],
  [(6883,false),(6888,true)],
  [(6888,false),(6893,true)],
  [(6893,false),(6898,true)],
  [(6898,false),(6903,true)],
  [(6903,false),(6908,true)],
  [(6908,false),(6913,true)],
  [(6913,false),(6918,true)],
  [(6918,false),(6923,true)],
  [(6923,false),(6928,true)],
  [(6928,false),(6933,true)],
  [(6933,false),(6938,true)],
  [(6938,false),(6943,true)],
  [(6943,false),(6948,true)],
  [(6948,false),(6953,true)],
  [(6953,false),(6958,true)],
  [(6958,false),(6963,true)],
  [(6963,false),(6968,true)],
  [(6968,false),(6973,true)],
  [(6973,false),(6978,true)],
  [(6977,false),(6982,true)],
  [(6978,false),(6983,true)],
  [(6982,false),(6987,true)],
  [(6983,false),(6988,true)],
  [(6987,false),(6992,true)],
  [(6988,false),(6993,true)],
  [(6992,false),(6997,true)],
  [(6993,false),(6998,true)],
  [(6997,false),(7002,true)],
  [(6998,false),(7003,true)],
  [(7002,false),(7007,true)],
  [(7003,false),(7008,true)],
  [(7007,false),(7012,true)],
  [(7008,false),(7013,true)],
  [(7012,false),(7017,true)],
  [(7013,false),(7018,true)],
  [(7017,false),(7022,true)],
  [(7018,false),(7023,true)],
  [(7022,false),(7027,true)],
  [(7023,false),(7028,true)],
  [(7027,false),(7032,true)],
  [(7028,false),(7033,true)],
  [(7032,false),(7037,true)],
  [(7033,false),(7038,true)],
  [(7037,false),(7042,true)],
  [(7038,false),(7043,true)],
  [(7042,false),(7047,true)],
  [(7043,false),(7048,true)],
  [(7047,false),(7052,true)],
  [(7048,false),(7053,true)],
  [(7052,false),(7057,true)],
  [(7053,false),(7058,true)],
  [(7057,false),(7062,true)],
  [(7058,false),(7063,true)],
  [(7062,false),(7067,true)],
  [(7063,false),(7068,true)],
  [(7067,false),(7072,true)],
  [(7068,false),(7073,true)],
  [(7072,false),(7077,true)],
  [(7073,false),(7078,true)],
  [(7077,false),(7082,true)],
  [(7078,false),(7083,true)],
  [(7082,false),(7087,true)],
  [(7083,false),(7088,true)],
  [(7087,false),(7092,true)],
  [(7088,false),(7093,true)],
  [(7092,false),(7097,true)],
  [(7093,false),(7098,true)],
  [(7097,false),(7102,true)],
  [(7098,false),(7103,true)],
  [(7102,false),(7107,true)],
  [(7103,false),(7108,true)],
  [(7107,false),(7112,true)],
  [(7108,false),(7113,true)],
  [(7112,false),(7117,true)],
  [(7113,false),(7118,true)],
  [(7117,false),(7122,true)],
  [(7118,false),(7123,true)],
  [(4571,false),(7122,false),(7128,true)],
  [(7128,false),(7133,true)],
  [(7133,false),(7138,true)],
  [(7138,false),(7143,true)],
  [(7143,false),(7148,true)],
  [(7148,false),(7153,true)],
  [(7153,false),(7158,true)],
  [(7158,false),(7163,true)],
  [(7163,false),(7168,true)],
  [(7168,false),(7173,true)],
  [(7173,false),(7178,true)],
  [(7178,false),(7183,true)],
  [(7183,false),(7188,true)],
  [(7188,false),(7193,true)],
  [(7193,false),(7198,true)],
  [(7198,false),(7203,true)],
  [(4604,false),(7203,false)],
  [(4571,false),(7123,false)],
  [(2481,true),(2359,true),(2363,true),(2483,true),(2482,true),(6977,true),(6813,true)],
  [(2857,true),(2487,false),(3106,true)],
  [(2487,false),(3106,true)]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 120000000 in
theorem replays234602 : verified db234602 128 129 = true := by
  decide +kernel

end Packing33Pilot.Rup.HintFree
