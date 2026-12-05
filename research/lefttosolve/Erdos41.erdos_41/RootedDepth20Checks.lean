module

prelude
public import FrontierSearch
public import FrontierBitset

@[expose] public section

namespace Erdos41.RootedDepth20Checks

/-- The search stores its starting row with the most recent entry first. -/
def reversedPrefix : List Nat := [1566,1297,1007,769,546,393,300,126,83,38,26,4,1,0]

/-- Strict cubic deadlines for the rational threshold 7330/6859. -/
def deadline (i : Nat) : Nat := (7330*i^3-1)/6859

set_option maxRecDepth 32768
set_option maxHeartbeats 800000000
set_option exponentiation.threshold 32768
set_option Elab.async false

/-- The initial admissible successors are listed so their remaining searches
can be verified as separate kernel computations. -/
def kids : List Nat := [2704,2898,2926,2971,3000,3022,3058,3112,3123,3141,3146,3148,3164,3167,3179,3191,3193,3195,3196,3203,3205,3209,3222,3234,3240,3246,3260,3261,3264,3271,3274,3277,3289,3292,3313,3327,3330,3335,3343,3346,3347,3350,3364,3376,3381,3385,3386,3388,3389,3403,3410,3411,3412,3413,3417,3419,3420,3429,3433,3434,3436,3440,3443,3445,3447,3448,3452,3455,3456,3457,3458,3462,3463,3464,3478,3479,3481,3484,3485,3489,3491,3500,3501,3503,3509,3513,3515,3519,3522,3527,3529,3530,3533,3535,3540,3543,3546,3547,3558,3561,3564,3573,3581,3582,3584,3585,3586,3598,3603,3604]

theorem covers : FrontierSearch.allBits (fun y => kids.contains y)
    ((deadline 15).log2+1) 0 (FrontierSearch.available FrontierBitset.blocked (deadline 15)
      reversedPrefix)=true := by decide +kernel

private def childDies (x : Nat) : Bool :=
  FrontierSearch.empty FrontierBitset.blocked deadline 5 15 (x::reversedPrefix)

private theorem all_kids (p : Nat → Bool)
    (h0 : p 2704=true)
    (h1 : p 2898=true)
    (h2 : p 2926=true)
    (h3 : p 2971=true)
    (h4 : p 3000=true)
    (h5 : p 3022=true)
    (h6 : p 3058=true)
    (h7 : p 3112=true)
    (h8 : p 3123=true)
    (h9 : p 3141=true)
    (h10 : p 3146=true)
    (h11 : p 3148=true)
    (h12 : p 3164=true)
    (h13 : p 3167=true)
    (h14 : p 3179=true)
    (h15 : p 3191=true)
    (h16 : p 3193=true)
    (h17 : p 3195=true)
    (h18 : p 3196=true)
    (h19 : p 3203=true)
    (h20 : p 3205=true)
    (h21 : p 3209=true)
    (h22 : p 3222=true)
    (h23 : p 3234=true)
    (h24 : p 3240=true)
    (h25 : p 3246=true)
    (h26 : p 3260=true)
    (h27 : p 3261=true)
    (h28 : p 3264=true)
    (h29 : p 3271=true)
    (h30 : p 3274=true)
    (h31 : p 3277=true)
    (h32 : p 3289=true)
    (h33 : p 3292=true)
    (h34 : p 3313=true)
    (h35 : p 3327=true)
    (h36 : p 3330=true)
    (h37 : p 3335=true)
    (h38 : p 3343=true)
    (h39 : p 3346=true)
    (h40 : p 3347=true)
    (h41 : p 3350=true)
    (h42 : p 3364=true)
    (h43 : p 3376=true)
    (h44 : p 3381=true)
    (h45 : p 3385=true)
    (h46 : p 3386=true)
    (h47 : p 3388=true)
    (h48 : p 3389=true)
    (h49 : p 3403=true)
    (h50 : p 3410=true)
    (h51 : p 3411=true)
    (h52 : p 3412=true)
    (h53 : p 3413=true)
    (h54 : p 3417=true)
    (h55 : p 3419=true)
    (h56 : p 3420=true)
    (h57 : p 3429=true)
    (h58 : p 3433=true)
    (h59 : p 3434=true)
    (h60 : p 3436=true)
    (h61 : p 3440=true)
    (h62 : p 3443=true)
    (h63 : p 3445=true)
    (h64 : p 3447=true)
    (h65 : p 3448=true)
    (h66 : p 3452=true)
    (h67 : p 3455=true)
    (h68 : p 3456=true)
    (h69 : p 3457=true)
    (h70 : p 3458=true)
    (h71 : p 3462=true)
    (h72 : p 3463=true)
    (h73 : p 3464=true)
    (h74 : p 3478=true)
    (h75 : p 3479=true)
    (h76 : p 3481=true)
    (h77 : p 3484=true)
    (h78 : p 3485=true)
    (h79 : p 3489=true)
    (h80 : p 3491=true)
    (h81 : p 3500=true)
    (h82 : p 3501=true)
    (h83 : p 3503=true)
    (h84 : p 3509=true)
    (h85 : p 3513=true)
    (h86 : p 3515=true)
    (h87 : p 3519=true)
    (h88 : p 3522=true)
    (h89 : p 3527=true)
    (h90 : p 3529=true)
    (h91 : p 3530=true)
    (h92 : p 3533=true)
    (h93 : p 3535=true)
    (h94 : p 3540=true)
    (h95 : p 3543=true)
    (h96 : p 3546=true)
    (h97 : p 3547=true)
    (h98 : p 3558=true)
    (h99 : p 3561=true)
    (h100 : p 3564=true)
    (h101 : p 3573=true)
    (h102 : p 3581=true)
    (h103 : p 3582=true)
    (h104 : p 3584=true)
    (h105 : p 3585=true)
    (h106 : p 3586=true)
    (h107 : p 3598=true)
    (h108 : p 3603=true)
    (h109 : p 3604=true) : kids.all p=true :=
  Bool.and_eq_true_iff.mpr ⟨h0,
    Bool.and_eq_true_iff.mpr ⟨h1,
    Bool.and_eq_true_iff.mpr ⟨h2,
    Bool.and_eq_true_iff.mpr ⟨h3,
    Bool.and_eq_true_iff.mpr ⟨h4,
    Bool.and_eq_true_iff.mpr ⟨h5,
    Bool.and_eq_true_iff.mpr ⟨h6,
    Bool.and_eq_true_iff.mpr ⟨h7,
    Bool.and_eq_true_iff.mpr ⟨h8,
    Bool.and_eq_true_iff.mpr ⟨h9,
    Bool.and_eq_true_iff.mpr ⟨h10,
    Bool.and_eq_true_iff.mpr ⟨h11,
    Bool.and_eq_true_iff.mpr ⟨h12,
    Bool.and_eq_true_iff.mpr ⟨h13,
    Bool.and_eq_true_iff.mpr ⟨h14,
    Bool.and_eq_true_iff.mpr ⟨h15,
    Bool.and_eq_true_iff.mpr ⟨h16,
    Bool.and_eq_true_iff.mpr ⟨h17,
    Bool.and_eq_true_iff.mpr ⟨h18,
    Bool.and_eq_true_iff.mpr ⟨h19,
    Bool.and_eq_true_iff.mpr ⟨h20,
    Bool.and_eq_true_iff.mpr ⟨h21,
    Bool.and_eq_true_iff.mpr ⟨h22,
    Bool.and_eq_true_iff.mpr ⟨h23,
    Bool.and_eq_true_iff.mpr ⟨h24,
    Bool.and_eq_true_iff.mpr ⟨h25,
    Bool.and_eq_true_iff.mpr ⟨h26,
    Bool.and_eq_true_iff.mpr ⟨h27,
    Bool.and_eq_true_iff.mpr ⟨h28,
    Bool.and_eq_true_iff.mpr ⟨h29,
    Bool.and_eq_true_iff.mpr ⟨h30,
    Bool.and_eq_true_iff.mpr ⟨h31,
    Bool.and_eq_true_iff.mpr ⟨h32,
    Bool.and_eq_true_iff.mpr ⟨h33,
    Bool.and_eq_true_iff.mpr ⟨h34,
    Bool.and_eq_true_iff.mpr ⟨h35,
    Bool.and_eq_true_iff.mpr ⟨h36,
    Bool.and_eq_true_iff.mpr ⟨h37,
    Bool.and_eq_true_iff.mpr ⟨h38,
    Bool.and_eq_true_iff.mpr ⟨h39,
    Bool.and_eq_true_iff.mpr ⟨h40,
    Bool.and_eq_true_iff.mpr ⟨h41,
    Bool.and_eq_true_iff.mpr ⟨h42,
    Bool.and_eq_true_iff.mpr ⟨h43,
    Bool.and_eq_true_iff.mpr ⟨h44,
    Bool.and_eq_true_iff.mpr ⟨h45,
    Bool.and_eq_true_iff.mpr ⟨h46,
    Bool.and_eq_true_iff.mpr ⟨h47,
    Bool.and_eq_true_iff.mpr ⟨h48,
    Bool.and_eq_true_iff.mpr ⟨h49,
    Bool.and_eq_true_iff.mpr ⟨h50,
    Bool.and_eq_true_iff.mpr ⟨h51,
    Bool.and_eq_true_iff.mpr ⟨h52,
    Bool.and_eq_true_iff.mpr ⟨h53,
    Bool.and_eq_true_iff.mpr ⟨h54,
    Bool.and_eq_true_iff.mpr ⟨h55,
    Bool.and_eq_true_iff.mpr ⟨h56,
    Bool.and_eq_true_iff.mpr ⟨h57,
    Bool.and_eq_true_iff.mpr ⟨h58,
    Bool.and_eq_true_iff.mpr ⟨h59,
    Bool.and_eq_true_iff.mpr ⟨h60,
    Bool.and_eq_true_iff.mpr ⟨h61,
    Bool.and_eq_true_iff.mpr ⟨h62,
    Bool.and_eq_true_iff.mpr ⟨h63,
    Bool.and_eq_true_iff.mpr ⟨h64,
    Bool.and_eq_true_iff.mpr ⟨h65,
    Bool.and_eq_true_iff.mpr ⟨h66,
    Bool.and_eq_true_iff.mpr ⟨h67,
    Bool.and_eq_true_iff.mpr ⟨h68,
    Bool.and_eq_true_iff.mpr ⟨h69,
    Bool.and_eq_true_iff.mpr ⟨h70,
    Bool.and_eq_true_iff.mpr ⟨h71,
    Bool.and_eq_true_iff.mpr ⟨h72,
    Bool.and_eq_true_iff.mpr ⟨h73,
    Bool.and_eq_true_iff.mpr ⟨h74,
    Bool.and_eq_true_iff.mpr ⟨h75,
    Bool.and_eq_true_iff.mpr ⟨h76,
    Bool.and_eq_true_iff.mpr ⟨h77,
    Bool.and_eq_true_iff.mpr ⟨h78,
    Bool.and_eq_true_iff.mpr ⟨h79,
    Bool.and_eq_true_iff.mpr ⟨h80,
    Bool.and_eq_true_iff.mpr ⟨h81,
    Bool.and_eq_true_iff.mpr ⟨h82,
    Bool.and_eq_true_iff.mpr ⟨h83,
    Bool.and_eq_true_iff.mpr ⟨h84,
    Bool.and_eq_true_iff.mpr ⟨h85,
    Bool.and_eq_true_iff.mpr ⟨h86,
    Bool.and_eq_true_iff.mpr ⟨h87,
    Bool.and_eq_true_iff.mpr ⟨h88,
    Bool.and_eq_true_iff.mpr ⟨h89,
    Bool.and_eq_true_iff.mpr ⟨h90,
    Bool.and_eq_true_iff.mpr ⟨h91,
    Bool.and_eq_true_iff.mpr ⟨h92,
    Bool.and_eq_true_iff.mpr ⟨h93,
    Bool.and_eq_true_iff.mpr ⟨h94,
    Bool.and_eq_true_iff.mpr ⟨h95,
    Bool.and_eq_true_iff.mpr ⟨h96,
    Bool.and_eq_true_iff.mpr ⟨h97,
    Bool.and_eq_true_iff.mpr ⟨h98,
    Bool.and_eq_true_iff.mpr ⟨h99,
    Bool.and_eq_true_iff.mpr ⟨h100,
    Bool.and_eq_true_iff.mpr ⟨h101,
    Bool.and_eq_true_iff.mpr ⟨h102,
    Bool.and_eq_true_iff.mpr ⟨h103,
    Bool.and_eq_true_iff.mpr ⟨h104,
    Bool.and_eq_true_iff.mpr ⟨h105,
    Bool.and_eq_true_iff.mpr ⟨h106,
    Bool.and_eq_true_iff.mpr ⟨h107,
    Bool.and_eq_true_iff.mpr ⟨h108,
    Bool.and_eq_true_iff.mpr ⟨h109,rfl⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem dead : kids.all childDies=true := by
  apply all_kids childDies <;> decide +kernel

theorem child_dead (x : Nat) (hx : x ∈ kids) :
    FrontierSearch.empty FrontierBitset.blocked deadline 5 15 (x::reversedPrefix)=true :=
  List.all_eq_true.mp dead x hx

end Erdos41.RootedDepth20Checks
#print axioms Erdos41.RootedDepth20Checks.covers
#print axioms Erdos41.RootedDepth20Checks.child_dead
