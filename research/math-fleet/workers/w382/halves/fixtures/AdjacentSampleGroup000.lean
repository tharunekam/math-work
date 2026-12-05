import AdjacentAssembly
import AdjacentSampleAtoms000

namespace Erdos142Interval90.AdjacentHalves.AdjacentSampleGroup000
open FourTermInterval FourTermInterval.AffineCover FourTermInterval.Extrema FourTermInterval.AffineCover.DigitCover
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private theorem tree00_000 : ConditionalBranch bounds 90 40 (sites 12453855102775 true) (sites 12453855102775 false) :=
  DigitCover.checked (d := 1) (z := 215490262910967673770613421602071795390359712717218316966624230107316311961948992550894087841871805670768131118050790991674773820680658844047239482445719409546848866037968366260376032602853092439868424737789040992661957624835151210108762086858253835674149889545240616858324759578576127927844559532316785228410614847717621692448914113566359253645036372595195456744260370962578637710829494300833474795260084853221822924775840531294999950986626896071264040466312585538816920283468398352578555282855190513363561803768397045934622868494089748136425626395626500785575575322619406044611499223778602899644557586355263995470803857210965643262209365680372352393935070099874485208359648109131497149859065656967221557757308496438120630127455435053466124715441476019532990433010352974498493015051955388575168133758595986871503018533425669747686808557953532443710757797891) [(Atoms.AdjacentSampleA0013,1),(Atoms.AdjacentSampleA0016,1),(Atoms.AdjacentSampleA0011,1),(Atoms.AdjacentSampleA0017,1),(Atoms.AdjacentSampleA0014,1),(Atoms.AdjacentSampleA0015,1),(Atoms.AdjacentSampleA0009,1),(Atoms.AdjacentSampleA0008,1),(Atoms.AdjacentSampleA0012,1),(Atoms.AdjacentSampleA0000,1),(Atoms.AdjacentSampleA0010,1),(Atoms.AdjacentSampleA0006,1),(Atoms.AdjacentSampleA0007,1),(Atoms.AdjacentSampleA0003,1),(Atoms.AdjacentSampleA0001,1),(Atoms.AdjacentSampleA0004,1),(Atoms.AdjacentSampleA0005,1),(Atoms.AdjacentSampleA0002,1),(Atoms.AdjacentSampleA0018,1)] (by decide +kernel)

private theorem bound00 {s : Nat → Bool} (bs : BankSound bounds) (free : Free s 90)
    (hm : mask s 0 45 = 12453855102775) : count s 0 90 ≤ 40 :=
  tree00_000 bs s free (fun _ h => on_sites hm h) (fun _ h => on_sites hm h)

def words : List Nat := [12453855102775]
theorem family : Family words := by
  intro s bs free member
  simp only [words,List.mem_cons,List.not_mem_nil,or_false] at member
  exact bound00 bs free member
#print axioms family
end Erdos142Interval90.AdjacentHalves.AdjacentSampleGroup000
