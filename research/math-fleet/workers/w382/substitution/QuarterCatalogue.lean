import Extrema

namespace Erdos142Interval90.QuarterCatalogue
open FourTermInterval FourTermInterval.Extrema
set_option maxHeartbeats 0
set_option maxRecDepth 32768
def targets : List Nat := [6003255,6003259,7033703,7220461,7452855,7461431,7562603,7576119,7744743,7744749,7744967,7769799]
private theorem split {i n need code : Nat} {p : List Nat}
    (off : classify id targets n (i+1) p code need = true)
    (on : (!allowed p i || classify id targets n (i+1) (i::p) (code+2^i) (need-1)) = true) :
    classify id targets (n+1) i p code need = true := by
  change (_ || (_ && _)) = true
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨off,on⟩))
private theorem part000 : classify id targets 17 6 [] 0 14 = true :=
  by decide +kernel
private theorem part001 : classify id targets 17 6 [5] 32 13 = true :=
  by decide +kernel
private theorem part002 : classify id targets 18 5 [] 0 14 = true :=
  split part000 (Bool.or_eq_true_iff.mpr (Or.inr part001))
private theorem part003 : classify id targets 17 6 [4] 16 13 = true :=
  by decide +kernel
private theorem part004 : classify id targets 17 6 [5,4] 48 12 = true :=
  by decide +kernel
private theorem part005 : classify id targets 18 5 [4] 16 13 = true :=
  split part003 (Bool.or_eq_true_iff.mpr (Or.inr part004))
private theorem part006 : classify id targets 19 4 [] 0 14 = true :=
  split part002 (Bool.or_eq_true_iff.mpr (Or.inr part005))
private theorem part007 : classify id targets 17 6 [3] 8 13 = true :=
  by decide +kernel
private theorem part008 : classify id targets 17 6 [5,3] 40 12 = true :=
  by decide +kernel
private theorem part009 : classify id targets 18 5 [3] 8 13 = true :=
  split part007 (Bool.or_eq_true_iff.mpr (Or.inr part008))
private theorem part010 : classify id targets 17 6 [4,3] 24 12 = true :=
  by decide +kernel
private theorem part011 : classify id targets 17 6 [5,4,3] 56 11 = true :=
  by decide +kernel
private theorem part012 : classify id targets 18 5 [4,3] 24 12 = true :=
  split part010 (Bool.or_eq_true_iff.mpr (Or.inr part011))
private theorem part013 : classify id targets 19 4 [3] 8 13 = true :=
  split part009 (Bool.or_eq_true_iff.mpr (Or.inr part012))
private theorem part014 : classify id targets 20 3 [] 0 14 = true :=
  split part006 (Bool.or_eq_true_iff.mpr (Or.inr part013))
private theorem part015 : classify id targets 17 6 [2] 4 13 = true :=
  by decide +kernel
private theorem part016 : classify id targets 17 6 [5,2] 36 12 = true :=
  by decide +kernel
private theorem part017 : classify id targets 18 5 [2] 4 13 = true :=
  split part015 (Bool.or_eq_true_iff.mpr (Or.inr part016))
private theorem part018 : classify id targets 17 6 [4,2] 20 12 = true :=
  by decide +kernel
private theorem part019 : classify id targets 17 6 [5,4,2] 52 11 = true :=
  by decide +kernel
private theorem part020 : classify id targets 18 5 [4,2] 20 12 = true :=
  split part018 (Bool.or_eq_true_iff.mpr (Or.inr part019))
private theorem part021 : classify id targets 19 4 [2] 4 13 = true :=
  split part017 (Bool.or_eq_true_iff.mpr (Or.inr part020))
private theorem part022 : classify id targets 17 6 [3,2] 12 12 = true :=
  by decide +kernel
private theorem part023 : classify id targets 17 6 [5,3,2] 44 11 = true :=
  by decide +kernel
private theorem part024 : classify id targets 18 5 [3,2] 12 12 = true :=
  split part022 (Bool.or_eq_true_iff.mpr (Or.inr part023))
private theorem part025 : classify id targets 17 6 [4,3,2] 28 11 = true :=
  by decide +kernel
private theorem part026 : classify id targets 18 5 [4,3,2] 28 11 = true :=
  split part025 (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
private theorem part027 : classify id targets 19 4 [3,2] 12 12 = true :=
  split part024 (Bool.or_eq_true_iff.mpr (Or.inr part026))
private theorem part028 : classify id targets 20 3 [2] 4 13 = true :=
  split part021 (Bool.or_eq_true_iff.mpr (Or.inr part027))
private theorem part029 : classify id targets 21 2 [] 0 14 = true :=
  split part014 (Bool.or_eq_true_iff.mpr (Or.inr part028))
private theorem part030 : classify id targets 17 6 [1] 2 13 = true :=
  by decide +kernel
private theorem part031 : classify id targets 17 6 [5,1] 34 12 = true :=
  by decide +kernel
private theorem part032 : classify id targets 18 5 [1] 2 13 = true :=
  split part030 (Bool.or_eq_true_iff.mpr (Or.inr part031))
private theorem part033 : classify id targets 17 6 [4,1] 18 12 = true :=
  by decide +kernel
private theorem part034 : classify id targets 17 6 [5,4,1] 50 11 = true :=
  by decide +kernel
private theorem part035 : classify id targets 18 5 [4,1] 18 12 = true :=
  split part033 (Bool.or_eq_true_iff.mpr (Or.inr part034))
private theorem part036 : classify id targets 19 4 [1] 2 13 = true :=
  split part032 (Bool.or_eq_true_iff.mpr (Or.inr part035))
private theorem part037 : classify id targets 17 6 [3,1] 10 12 = true :=
  by decide +kernel
private theorem part038 : classify id targets 17 6 [5,3,1] 42 11 = true :=
  by decide +kernel
private theorem part039 : classify id targets 18 5 [3,1] 10 12 = true :=
  split part037 (Bool.or_eq_true_iff.mpr (Or.inr part038))
private theorem part040 : classify id targets 17 6 [4,3,1] 26 11 = true :=
  by decide +kernel
private theorem part041 : classify id targets 17 6 [5,4,3,1] 58 10 = true :=
  by decide +kernel
private theorem part042 : classify id targets 18 5 [4,3,1] 26 11 = true :=
  split part040 (Bool.or_eq_true_iff.mpr (Or.inr part041))
private theorem part043 : classify id targets 19 4 [3,1] 10 12 = true :=
  split part039 (Bool.or_eq_true_iff.mpr (Or.inr part042))
private theorem part044 : classify id targets 20 3 [1] 2 13 = true :=
  split part036 (Bool.or_eq_true_iff.mpr (Or.inr part043))
private theorem part045 : classify id targets 17 6 [2,1] 6 12 = true :=
  by decide +kernel
private theorem part046 : classify id targets 17 6 [5,2,1] 38 11 = true :=
  by decide +kernel
private theorem part047 : classify id targets 18 5 [2,1] 6 12 = true :=
  split part045 (Bool.or_eq_true_iff.mpr (Or.inr part046))
private theorem part048 : classify id targets 17 6 [4,2,1] 22 11 = true :=
  by decide +kernel
private theorem part049 : classify id targets 17 6 [5,4,2,1] 54 10 = true :=
  by decide +kernel
private theorem part050 : classify id targets 18 5 [4,2,1] 22 11 = true :=
  split part048 (Bool.or_eq_true_iff.mpr (Or.inr part049))
private theorem part051 : classify id targets 19 4 [2,1] 6 12 = true :=
  split part047 (Bool.or_eq_true_iff.mpr (Or.inr part050))
private theorem part052 : classify id targets 17 6 [3,2,1] 14 11 = true :=
  by decide +kernel
private theorem part053 : classify id targets 17 6 [5,3,2,1] 46 10 = true :=
  by decide +kernel
private theorem part054 : classify id targets 18 5 [3,2,1] 14 11 = true :=
  split part052 (Bool.or_eq_true_iff.mpr (Or.inr part053))
private theorem part055 : classify id targets 19 4 [3,2,1] 14 11 = true :=
  split part054 (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
private theorem part056 : classify id targets 20 3 [2,1] 6 12 = true :=
  split part051 (Bool.or_eq_true_iff.mpr (Or.inr part055))
private theorem part057 : classify id targets 21 2 [1] 2 13 = true :=
  split part044 (Bool.or_eq_true_iff.mpr (Or.inr part056))
private theorem part058 : classify id targets 22 1 [] 0 14 = true :=
  split part029 (Bool.or_eq_true_iff.mpr (Or.inr part057))
private theorem part059 : classify id targets 17 6 [0] 1 13 = true :=
  by decide +kernel
private theorem part060 : classify id targets 17 6 [5,0] 33 12 = true :=
  by decide +kernel
private theorem part061 : classify id targets 18 5 [0] 1 13 = true :=
  split part059 (Bool.or_eq_true_iff.mpr (Or.inr part060))
private theorem part062 : classify id targets 17 6 [4,0] 17 12 = true :=
  by decide +kernel
private theorem part063 : classify id targets 17 6 [5,4,0] 49 11 = true :=
  by decide +kernel
private theorem part064 : classify id targets 18 5 [4,0] 17 12 = true :=
  split part062 (Bool.or_eq_true_iff.mpr (Or.inr part063))
private theorem part065 : classify id targets 19 4 [0] 1 13 = true :=
  split part061 (Bool.or_eq_true_iff.mpr (Or.inr part064))
private theorem part066 : classify id targets 17 6 [3,0] 9 12 = true :=
  by decide +kernel
private theorem part067 : classify id targets 17 6 [5,3,0] 41 11 = true :=
  by decide +kernel
private theorem part068 : classify id targets 18 5 [3,0] 9 12 = true :=
  split part066 (Bool.or_eq_true_iff.mpr (Or.inr part067))
private theorem part069 : classify id targets 17 6 [4,3,0] 25 11 = true :=
  by decide +kernel
private theorem part070 : classify id targets 17 6 [5,4,3,0] 57 10 = true :=
  by decide +kernel
private theorem part071 : classify id targets 18 5 [4,3,0] 25 11 = true :=
  split part069 (Bool.or_eq_true_iff.mpr (Or.inr part070))
private theorem part072 : classify id targets 19 4 [3,0] 9 12 = true :=
  split part068 (Bool.or_eq_true_iff.mpr (Or.inr part071))
private theorem part073 : classify id targets 20 3 [0] 1 13 = true :=
  split part065 (Bool.or_eq_true_iff.mpr (Or.inr part072))
private theorem part074 : classify id targets 17 6 [2,0] 5 12 = true :=
  by decide +kernel
private theorem part075 : classify id targets 17 6 [5,2,0] 37 11 = true :=
  by decide +kernel
private theorem part076 : classify id targets 18 5 [2,0] 5 12 = true :=
  split part074 (Bool.or_eq_true_iff.mpr (Or.inr part075))
private theorem part077 : classify id targets 17 6 [4,2,0] 21 11 = true :=
  by decide +kernel
private theorem part078 : classify id targets 17 6 [5,4,2,0] 53 10 = true :=
  by decide +kernel
private theorem part079 : classify id targets 18 5 [4,2,0] 21 11 = true :=
  split part077 (Bool.or_eq_true_iff.mpr (Or.inr part078))
private theorem part080 : classify id targets 19 4 [2,0] 5 12 = true :=
  split part076 (Bool.or_eq_true_iff.mpr (Or.inr part079))
private theorem part081 : classify id targets 17 6 [3,2,0] 13 11 = true :=
  by decide +kernel
private theorem part082 : classify id targets 17 6 [5,3,2,0] 45 10 = true :=
  by decide +kernel
private theorem part083 : classify id targets 18 5 [3,2,0] 13 11 = true :=
  split part081 (Bool.or_eq_true_iff.mpr (Or.inr part082))
private theorem part084 : classify id targets 17 6 [4,3,2,0] 29 10 = true :=
  by decide +kernel
private theorem part085 : classify id targets 18 5 [4,3,2,0] 29 10 = true :=
  split part084 (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
private theorem part086 : classify id targets 19 4 [3,2,0] 13 11 = true :=
  split part083 (Bool.or_eq_true_iff.mpr (Or.inr part085))
private theorem part087 : classify id targets 20 3 [2,0] 5 12 = true :=
  split part080 (Bool.or_eq_true_iff.mpr (Or.inr part086))
private theorem part088 : classify id targets 21 2 [0] 1 13 = true :=
  split part073 (Bool.or_eq_true_iff.mpr (Or.inr part087))
private theorem part089 : classify id targets 17 6 [1,0] 3 12 = true :=
  by decide +kernel
private theorem part090 : classify id targets 17 6 [5,1,0] 35 11 = true :=
  by decide +kernel
private theorem part091 : classify id targets 18 5 [1,0] 3 12 = true :=
  split part089 (Bool.or_eq_true_iff.mpr (Or.inr part090))
private theorem part092 : classify id targets 17 6 [4,1,0] 19 11 = true :=
  by decide +kernel
private theorem part093 : classify id targets 17 6 [5,4,1,0] 51 10 = true :=
  by decide +kernel
private theorem part094 : classify id targets 18 5 [4,1,0] 19 11 = true :=
  split part092 (Bool.or_eq_true_iff.mpr (Or.inr part093))
private theorem part095 : classify id targets 19 4 [1,0] 3 12 = true :=
  split part091 (Bool.or_eq_true_iff.mpr (Or.inr part094))
private theorem part096 : classify id targets 17 6 [3,1,0] 11 11 = true :=
  by decide +kernel
private theorem part097 : classify id targets 17 6 [5,3,1,0] 43 10 = true :=
  by decide +kernel
private theorem part098 : classify id targets 18 5 [3,1,0] 11 11 = true :=
  split part096 (Bool.or_eq_true_iff.mpr (Or.inr part097))
private theorem part099 : classify id targets 17 6 [4,3,1,0] 27 10 = true :=
  by decide +kernel
private theorem part100 : classify id targets 17 6 [5,4,3,1,0] 59 9 = true :=
  by decide +kernel
private theorem part101 : classify id targets 18 5 [4,3,1,0] 27 10 = true :=
  split part099 (Bool.or_eq_true_iff.mpr (Or.inr part100))
private theorem part102 : classify id targets 19 4 [3,1,0] 11 11 = true :=
  split part098 (Bool.or_eq_true_iff.mpr (Or.inr part101))
private theorem part103 : classify id targets 20 3 [1,0] 3 12 = true :=
  split part095 (Bool.or_eq_true_iff.mpr (Or.inr part102))
private theorem part104 : classify id targets 17 6 [2,1,0] 7 11 = true :=
  by decide +kernel
private theorem part105 : classify id targets 17 6 [5,2,1,0] 39 10 = true :=
  by decide +kernel
private theorem part106 : classify id targets 18 5 [2,1,0] 7 11 = true :=
  split part104 (Bool.or_eq_true_iff.mpr (Or.inr part105))
private theorem part107 : classify id targets 17 6 [4,2,1,0] 23 10 = true :=
  by decide +kernel
private theorem part108 : classify id targets 17 6 [5,4,2,1,0] 55 9 = true :=
  by decide +kernel
private theorem part109 : classify id targets 18 5 [4,2,1,0] 23 10 = true :=
  split part107 (Bool.or_eq_true_iff.mpr (Or.inr part108))
private theorem part110 : classify id targets 19 4 [2,1,0] 7 11 = true :=
  split part106 (Bool.or_eq_true_iff.mpr (Or.inr part109))
private theorem part111 : classify id targets 20 3 [2,1,0] 7 11 = true :=
  split part110 (Bool.or_eq_true_iff.mpr (Or.inl (by decide +kernel)))
private theorem part112 : classify id targets 21 2 [1,0] 3 12 = true :=
  split part103 (Bool.or_eq_true_iff.mpr (Or.inr part111))
private theorem part113 : classify id targets 22 1 [0] 1 13 = true :=
  split part088 (Bool.or_eq_true_iff.mpr (Or.inr part112))
private theorem part114 : classify id targets 23 0 [] 0 14 = true :=
  split part058 (Bool.or_eq_true_iff.mpr (Or.inr part113))
theorem classified {s : Nat → Bool} (free : Free s 23) (large : 14 ≤ count s 0 23) :
    mask s 0 23 ∈ targets := by
  have h := classify_sound (caps:=id) (targets:=targets) free (fun j len _ => count_le s j len)
    23 0 [] 0 14 (by decide) (by simp) large part114
  simpa using h
#print axioms classified
end Erdos142Interval90.QuarterCatalogue
