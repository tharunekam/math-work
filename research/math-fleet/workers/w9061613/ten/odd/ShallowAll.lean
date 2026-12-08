import ShallowChecks00
import ShallowChecks01
import ShallowChecks02
import ShallowChecks03
import ShallowChecks04
import ShallowChecks05
import ShallowChecks06
import ShallowChecks07
import ShallowChecks08
import ShallowChecks09
import ShallowChecks10
import ShallowChecks11
import ShallowChecks12
import ShallowChecks13
import ShallowChecks14
import ShallowChecks15
import ShallowChecks16
namespace PentominoShallowDiagonal

def first : Nat→Bool
  | 0 => true
  | i+1 => first i && row i

theorem at_index {i k : Nat} (ok : first k=true) (bound : i<k) : row i=true := by
  induction k with
  | zero => omega
  | succ k ih =>
    have p := Bool.and_eq_true_iff.mp ok
    by_cases same : i=k
    · simpa only [same] using p.2
    · exact ih p.1 (by omega)

set_option maxRecDepth 30000 in
theorem every : first 194=true := by
  simp only [first,checked0,checked1,checked2,checked3,checked4,checked5,checked6,checked7,checked8,checked9,checked10,checked11,checked12,checked13,checked14,checked15,checked16,checked17,checked18,checked19,checked20,checked21,checked22,checked23,checked24,checked25,checked26,checked27,checked28,checked29,checked30,checked31,checked32,checked33,checked34,checked35,checked36,checked37,checked38,checked39,checked40,checked41,checked42,checked43,checked44,checked45,checked46,checked47,checked48,checked49,checked50,checked51,checked52,checked53,checked54,checked55,checked56,checked57,checked58,checked59,checked60,checked61,checked62,checked63,checked64,checked65,checked66,checked67,checked68,checked69,checked70,checked71,checked72,checked73,checked74,checked75,checked76,checked77,checked78,checked79,checked80,checked81,checked82,checked83,checked84,checked85,checked86,checked87,checked88,checked89,checked90,checked91,checked92,checked93,checked94,checked95,checked96,checked97,checked98,checked99,checked100,checked101,checked102,checked103,checked104,checked105,checked106,checked107,checked108,checked109,checked110,checked111,checked112,checked113,checked114,checked115,checked116,checked117,checked118,checked119,checked120,checked121,checked122,checked123,checked124,checked125,checked126,checked127,checked128,checked129,checked130,checked131,checked132,checked133,checked134,checked135,checked136,checked137,checked138,checked139,checked140,checked141,checked142,checked143,checked144,checked145,checked146,checked147,checked148,checked149,checked150,checked151,checked152,checked153,checked154,checked155,checked156,checked157,checked158,checked159,checked160,checked161,checked162,checked163,checked164,checked165,checked166,checked167,checked168,checked169,checked170,checked171,checked172,checked173,checked174,checked175,checked176,checked177,checked178,checked179,checked180,checked181,checked182,checked183,checked184,checked185,checked186,checked187,checked188,checked189,checked190,checked191,checked192,checked193,Bool.and_self]

theorem checked_flags {i : Nat} (hi : i<194) : period i=true ∧ soundFlags i=true :=
  Bool.and_eq_true_iff.mp (at_index every hi)

end PentominoShallowDiagonal
#print axioms PentominoShallowDiagonal.checked_flags
