module
public import WitegMaskTables
public import WitegForest
public import Init.Data.Nat.Bitwise.Lemmas

@[expose] public section
namespace WitegRejectedCover
open WitegForest WitegMaskTables

/-- The ordinary and six-hole base lists from the exact-rational reference replay. -/
def ordinaryRows : List Nat := [
  2633, 2657, 2677, 2713, 2741, 2789, 2801, 2833, 2837, 2861, 2917, 2953,
  2969, 3041, 3089, 3137, 3209, 3217, 3221, 3229, 3301, 3313, 3329, 3373,
  3389, 3413, 3433, 3457, 3461, 3557, 3581, 3613, 3637, 3673, 3761, 3797,
  3821, 3853, 3889, 4001, 4021, 4049, 4057, 4129, 4133, 4153, 4201, 4217,
  4253, 4273, 4289, 4297, 4337, 4349, 4373, 4397, 4481, 4513, 4517, 4549,
  4561, 4597, 4649, 4729, 4733, 4801, 4813, 4861, 4877, 4889, 4909, 4933,
  4937, 4957, 4993, 5009, 5021, 5077, 5081, 5101, 5113, 5189, 5233, 5261,
  5309, 5413, 5437, 5477, 5501, 5521, 5573, 5653, 5669, 5693, 5737, 5741,
  5749, 5801, 5849, 5857, 5861, 5869, 5881, 5897, 5953, 5981, 6029, 6073,
  6089, 6101, 6133, 6173, 6197, 6221, 6257, 6269, 6277, 6317, 6329, 6361,
  6373, 6397, 6421, 6449, 6469, 6481, 6521, 6569, 6577, 6581, 6637, 6661,
  6673, 6709, 6733, 6737, 6761, 6781, 6793, 6829, 6841, 6857, 6869, 6917,
  6977, 7001, 7069, 7109, 7121, 7177, 7193, 7213, 7229, 7237, 7253, 7297,
  7309, 7333, 7349, 7369, 7393, 7417, 7477, 7481, 7529, 7537, 7541, 7573,
  7589, 7649, 7673, 7717, 7753, 7789, 7793, 7901, 7933, 7937, 7949, 7993,
  8009, 8053, 8069, 8093, 8101, 8161, 8209, 8233, 8237, 8269, 8273, 8293,
  8297, 8317, 8369, 8429, 8501, 8521, 8573, 8597, 8609, 8641, 8669, 8677,
  8681, 8689, 8693, 8737, 8741, 8761, 8821, 8837, 8849, 8861, 8893, 8929,
  8933, 8969, 9029, 9041, 9049, 9157, 9161, 9209, 9221, 9241, 9257, 9277,
  9337, 9341, 9349, 9377, 9397, 9461, 9473, 9497, 9521, 9533, 9601, 9629,
  9649, 9661, 9677, 9697, 9749, 9769, 9781, 9817, 9829, 9857, 9941, 9949,
  9973, 10009, 10061, 10093, 10141, 10169, 10177, 10193, 10253, 10289, 10301, 10313,
  10333, 10337, 10357, 10369, 10433, 10453, 10477, 10513, 10529, 10589, 10597, 10601,
  10613, 10657, 10709, 10733, 10753, 10781, 10837, 10853, 10861, 10889, 10909, 10949,
  10973, 10993, 11057, 11069, 11113, 11117, 11149, 11161, 11173, 11177, 11197, 11257,
  11261, 11317, 11321, 11353, 11369, 11393, 11437, 11489, 11497, 11549, 11617, 11621,
  11657, 11677, 11681, 11689, 11701, 11789, 11801, 11813, 11821, 11833, 11909, 11941,
  11953, 11969, 11981, 12037, 12041, 12049, 12073, 12097, 12101, 12109, 12113, 12149,
  12157, 12197, 12269, 12277, 12281, 12289, 12301, 12329, 12373, 12401, 12409, 12413,
  12437, 12457, 12517, 12553, 12569, 12577, 12589, 12613, 12637, 12641, 12653, 12689,
  12697, 12713, 12721, 12757, 12781, 12809, 12829, 12841, 12853, 12889, 12893, 12941,
  12973, 13001, 13009, 13033, 13049, 13093, 13109, 13121, 13177, 13241, 13249, 13297,
  13309, 13381, 13397, 13417, 13421, 13441, 13457, 13469, 13477, 13513, 13537, 13553,
  13577, 13597, 13613, 13633, 13649, 13681, 13693, 13697, 13709, 13721, 13757, 13781,
  13829, 13841, 13873, 13877, 13901, 13913, 13921, 13933, 13997, 14009, 14081, 14149,
  14153, 14177, 14197, 14221, 14249, 14293, 14341, 14389, 14401, 14437, 14461, 14489,
  14533, 14537, 14549, 14557, 14561, 14621, 14629, 14633, 14653, 14669, 14713, 14717,
  14741, 14813, 14869, 14929, 14957, 14969, 15013, 15017, 15061, 15073, 15077, 15101,
  15121, 15137, 15149, 15161, 15173, 15217, 15233, 15241, 15269, 15313, 15373, 15377,
  15401, 15413, 15461, 15473, 15493, 15541, 15569, 15581, 15601, 15629, 15649, 15661,
  15737, 15761, 15773, 15809, 15817, 15877, 15881, 15889, 15913, 15937, 16001, 16033,
  16061, 16073, 16097, 16141, 16189, 16217, 16229, 16253, 16273, 16301, 16333, 16349,
  16381, 16417, 16421, 16433, 16477, 16481, 16493, 16553, 16561, 16573, 16633, 16649,
  16657, 16661, 16693, 16741, 16829, 16889, 16901, 16937, 16981, 16993, 17021, 17033,
  17053, 17077, 17093, 17117, 17137, 17189, 17209, 17257, 17317, 17321, 17333, 17341,
  17377, 17389, 17401, 17417, 17489, 17497, 17509, 17569, 17597, 17609, 17657, 17669,
  17681, 17729, 17737, 17761, 17789, 17881, 17909, 17921, 17957, 17977, 17981, 17989,
  18013, 18041, 18049, 18061, 18089, 18097, 18133, 18149, 18169, 18181, 18217, 18229,
  18257, 18269, 18289, 18313, 18329, 18341, 18353, 18397, 18401, 18413, 18433, 18457,
  18461, 18481, 18493, 18517, 18521, 18553, 18593, 18617, 18637, 18701, 18713, 18749,
  18757, 18793, 18797, 18869, 18917, 18973, 19001, 19069, 19073, 19081, 19121, 19157,
  19181, 19213, 19237, 19273, 19289, 19301, 19309, 19333, 19373, 19417, 19421, 19429,
  19433, 19441, 19457, 19469, 19489, 19541, 19577, 19597, 19609, 19681, 19709, 19717,
  19753, 19777, 19793, 19841, 19853, 19861, 19889, 19937, 19949, 19961, 19973, 19993,
  19997, 20021, 20089, 20101, 20113, 20129, 20149, 20161, 20173, 20177, 20233, 20249,
  20269, 20333, 20353, 20357, 20369, 20389, 20393, 20441, 20477, 20509, 20521, 20533,
  20549, 20593, 20641, 20681, 20693, 20717, 20753, 20773, 20789, 20809, 20849, 20857,
  20873, 20897, 20921, 20981, 21001, 21013, 21017, 21061, 21089, 21101, 21121, 21157,
  21169, 21193, 21221, 21277, 21313, 21317, 21341, 21377, 21397, 21401, 21433, 21481,
  21493, 21517, 21521, 21529, 21557, 21569, 21577, 21613, 21617, 21649, 21661, 21673,
  21701, 21713, 21737, 21757, 21773, 21817, 21821, 21841, 21881, 21893, 21929, 21937,
  21961, 21977, 21997, 22013, 22037, 22073, 22093, 22109, 22129, 22133, 22153, 22157,
  22229, 22273, 22349, 22369, 22381, 22397, 22409, 22433, 22469, 22481, 22501, 22541,
  22573, 22669, 22709, 22717, 22721, 22769, 22777, 22817, 22877, 22901, 22921, 22937,
  22961, 22973, 23021, 23029, 23041, 23053, 23081, 23173, 23189, 23197, 23201, 23209,
  23269, 23293, 23297, 23321, 23357, 23369, 23417, 23473, 23537, 23549, 23557, 23561,
  23581, 23593, 23609, 23629, 23669, 23689, 23741, 23753, 23773, 23789, 23801, 23813,
  23833, 23857, 23873, 23893, 23909, 23917, 23929, 23957, 23977, 23981, 24001, 24029,
  24077, 24097, 24109, 24113, 24121, 24133, 24137, 24169, 24181, 24197, 24281, 24317,
  24337, 24373, 24421, 24473, 24517, 24533, 24593, 24677, 24697, 24709, 24733, 24749,
  24781, 24793, 24809, 24821, 24841, 24889, 24953, 24977, 24989]
def sixHoleRows : List Nat := [
  2689, 2729, 2753, 2957, 3037, 3061, 3253, 3257, 3593, 3677, 3733, 4073,
  4637, 5273, 5333, 5657, 5813, 6053, 6217, 6301, 6553, 6701, 6997, 7489,
  7517, 7757, 7817, 7873, 7877, 8941, 9133, 9433, 10321, 10957, 12377, 12433,
  12821, 12917, 13229, 13729, 14029, 14173, 14281, 14449, 14797, 15277, 15329, 15641,
  15749, 15901, 16361, 16369, 16453, 16529, 17041, 17581, 18077, 19381, 19477, 19553,
  19913, 20297, 20749, 21269, 21589, 22453, 22621, 22741, 22993, 23333, 23677, 23869,
  24481]

private def encode : List Nat → Nat
  | [] => 0
  | w :: ws => (2 ^ tableIndex w) ||| encode ws

/-- Each set bit of the encoding identifies an actual member of the list. -/
private theorem encoded_mem (ws : List Nat) (k : Nat) (h : (encode ws).testBit k = true) :
    ∃ w ∈ ws, tableIndex w = k := by
  induction ws with
  | nil => simp [encode] at h
  | cons w ws ih =>
    simp only [encode, Nat.testBit_or, Nat.testBit_two_pow,
      Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with hw | ht
    · exact ⟨w, List.mem_cons_self, hw⟩
    · obtain ⟨v, hv, hk⟩ := ih ht
      exact ⟨v, List.mem_cons_of_mem _ hv, hk⟩

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem ordinary_bits : encode ordinaryRows = baseTable := by decide +kernel
private theorem hole_bits : encode sixHoleRows = residueTable ||| strongerTable := by decide +kernel

private def canonical (w : Nat) : Bool := 2629 + 4 * tableIndex w == w
private theorem ordinary_recover : ordinaryRows.all canonical = true := by decide +kernel
private theorem hole_recover : sixHoleRows.all canonical = true := by decide +kernel

private theorem recover {ws : List Nat} {w : Nat} (lo : 2626 ≤ w) (res : w % 4 = 1)
    (keys : ws.all canonical = true) (h : (encode ws).testBit (tableIndex w) = true) : w ∈ ws := by
  obtain ⟨v, hv, hk⟩ := encoded_mem ws _ h
  have key := List.all_eq_true.mp keys v hv
  have hvkey : 2629 + 4 * tableIndex v = v := beq_iff_eq.mp key
  rw [hk] at hvkey
  have hwkey : 2629 + 4 * tableIndex w = w := by unfold tableIndex; omega
  rwa [← hwkey, hvkey]

/-- Every rejected registered base belongs to an explicit numerical row. -/
theorem covers {w : Nat} (lo : 2626 ≤ w) (res : w % 4 = 1) (rej : kept w = false) :
    w ∈ ordinaryRows ∨ w ∈ sixHoleRows := by
  unfold kept at rej
  have bits : baseTable.testBit (tableIndex w) = true ∨
      (residueTable ||| strongerTable).testBit (tableIndex w) = true := by
    rw [Nat.testBit_or]
    simpa only [Bool.not_eq_false', Bool.or_eq_true, or_assoc] using rej
  rcases bits with b | h
  · exact Or.inl (recover lo res ordinary_recover (ordinary_bits ▸ b))
  · exact Or.inr (recover lo res hole_recover (hole_bits ▸ h))

/-- These two bounded row families are the remaining search computations. -/
def RowsClosed : Prop :=
  (∀ w ∈ ordinaryRows, (searchMode w 53 .ordinary).unresolved = 0) ∧
  (∀ w ∈ sixHoleRows, (searchMode w 53 .sixHoles).unresolved = 0)

theorem of_rows (closed : RowsClosed) {w : Nat} (lo : 2626 ≤ w)
    (res : w % 4 = 1) (rej : kept w = false) :
    ∃ e : Nat, e ≤ 53 ∧ ((searchMode w e .ordinary).unresolved = 0 ∨
      (searchMode w e .sixHoles).unresolved = 0) := by
  refine ⟨53, Nat.le_refl _, ?_⟩
  rcases covers lo res rej with ho | hh
  · exact Or.inl (closed.1 w ho)
  · exact Or.inr (closed.2 w hh)

/-- The two lists expose exactly 922 numerical obligations. -/
theorem row_counts : ordinaryRows.length = 849 ∧ sixHoleRows.length = 73 := by decide +kernel

/-- Structural form of the obligations, convenient for splicing row proof files. -/
def RowProofs (mode : Mode) : List Nat → Prop
  | [] => True
  | w :: ws => (searchMode w 53 mode).unresolved = 0 ∧ RowProofs mode ws

private theorem all_of_rowProofs {mode : Mode} {ws : List Nat} (proofs : RowProofs mode ws) :
    ∀ w ∈ ws, (searchMode w 53 mode).unresolved = 0 := by
  induction ws with
  | nil => simp
  | cons head tail ih =>
    intro w hw
    rcases List.mem_cons.mp hw with rfl | ht
    · exact proofs.1
    · exact ih proofs.2 w ht

theorem assemble (ordinary : RowProofs .ordinary ordinaryRows)
    (holes : RowProofs .sixHoles sixHoleRows) : RowsClosed :=
  ⟨all_of_rowProofs ordinary, all_of_rowProofs holes⟩

theorem splice {mode : Mode} {left right : List Nat}
    (l : RowProofs mode left) (r : RowProofs mode right) : RowProofs mode (left ++ right) := by
  induction left with
  | nil => exact r
  | cons head tail ih => exact ⟨l.1, ih l.2⟩

#print axioms covers
#print axioms assemble
#print axioms splice
#print axioms of_rows
end WitegRejectedCover
