import OMAReductions.R_oeis_a059958_R1_H2_R1

namespace A059958Core

def witness : Nat := 567969628457303709

def cap : Nat := witness*(witness+1)

def allowed : List Nat := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201]

def nonsquare (value : Nat) : Bool :=
  decide ((4*value+1).sqrt^2 ≠ 4*value+1)

def reject (bound : Nat) : List Nat → Nat → Nat → Bool
  | _, 0, acc => (List.range (bound/acc)).all fun i => nonsquare (acc*(i+1))
  | [], _+1, _ => true
  | p::ps, k+1, acc =>
    if bound < acc*((p::ps).take (k+1)).prod then true
    else reject bound ps k (acc*p) && reject bound ps (k+1) acc

end A059958Core

namespace A059958Core

private theorem transferEval {f g : Nat → List Nat → Nat → Nat → Bool}
    {b c k v : Nat} {xs ys : List Nat}
    (hf : f = g) (hb : b = c) (hs : xs = ys)
    (h : g c ys k v = true) : f b xs k v = true := by
  cases hf
  cases hb
  cases hs
  exact h

set_option maxHeartbeats 5000 in
theorem transferRegistered
    (h : reject cap allowed 24 1 = true) : OMA.R_oeis_a059958_R1_H2_R1.H2 := by
  unfold OMA.R_oeis_a059958_R1_H2_R1.H2
  apply transferEval (g := reject) (c := cap) (ys := allowed) (k := 24) (v := 1) _ _ _ h
  · funext bound xs k acc
    induction xs generalizing k acc with
    | nil => cases k <;> rfl'
    | cons p rest ih =>
      cases k with
      | zero => rfl'
      | succ k =>
        by_cases cut : bound < acc * ((p :: rest).take (k+1)).prod
        · change (if _ then true else _ && _) = (if _ then true else _ && _)
          rw [if_pos cut, if_pos cut]
        · change (if _ then true else _ && _) = (if _ then true else _ && _)
          rw [if_neg cut, if_neg cut, ih k (acc*p), ih (k+1) acc]
  all_goals rfl

end A059958Core
#print axioms A059958Core.transferRegistered
