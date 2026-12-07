import AmalgamationLevel6
import TerminalAtlas5359Geometry
import TerminalAtlas5360Geometry
import TerminalAtlas5361Geometry
import TerminalAtlas5362Geometry
import TerminalAtlas5363Geometry
import TerminalAtlas5364Geometry
import TerminalAtlas5365Geometry
import TerminalAtlas5366Geometry
import TerminalAtlas5367Geometry
import TerminalAtlas5368Geometry
import TerminalAtlas5369Geometry
import TerminalAtlas5370Geometry
import TerminalAtlas5371Geometry
import TerminalAtlas5372Geometry
import TerminalAtlas5373Geometry
import TerminalAtlas5374Geometry
import TerminalAtlas5375Geometry
import TerminalAtlas5376Geometry
import TerminalAtlas5377Geometry
import TerminalAtlas5378Geometry
import TerminalAtlas5379Geometry
import TerminalAtlas5380Geometry
import TerminalAtlas5381Geometry
import TerminalAtlas5382Geometry
import TerminalAtlas5383Geometry
import TerminalAtlas5384Geometry
import TerminalAtlas5385Geometry
import TerminalAtlas5386Geometry
import TerminalAtlas5387Geometry
import TerminalAtlas5388Geometry
import TerminalAtlas5389Geometry
import TerminalAtlas5390Geometry
import TerminalAtlas5391Geometry
import TerminalAtlas5392Geometry
import TerminalAtlas5393Geometry
import TerminalAtlas5394Geometry
import TerminalAtlas5395Geometry
import TerminalAtlas5396Geometry
import TerminalAtlas5397Geometry
import TerminalAtlas5398Geometry
import TerminalAtlas5399Geometry
import TerminalAtlas5400Geometry
import TerminalAtlas5401Geometry
import TerminalAtlas5402Geometry
import TerminalAtlas5403Geometry
import TerminalAtlas5404Geometry
import TerminalAtlas5405Geometry
import TerminalAtlas5406Geometry
import TerminalAtlas5407Geometry
import TerminalAtlas5408Geometry
import TerminalAtlas5409Geometry
import TerminalAtlas5410Geometry
import TerminalAtlas5411Geometry
import TerminalAtlas5412Geometry
import TerminalAtlas5413Geometry
import TerminalAtlas5414Geometry
import TerminalAtlas5415Geometry
import TerminalAtlas5416Geometry
import TerminalAtlas5417Geometry
import TerminalAtlas5418Geometry
import TerminalAtlas5419Geometry
import TerminalAtlas5420Geometry
import TerminalAtlas5421Geometry
import TerminalAtlas5422Geometry
import TerminalAtlas5423Geometry
import TerminalAtlas5424Geometry
import TerminalAtlas5425Geometry
import TerminalAtlas5426Geometry
import TerminalAtlas5427Geometry
import TerminalAtlas5428Geometry
import TerminalAtlas5429Geometry
import TerminalAtlas5430Geometry
import TerminalAtlas5431Geometry
import TerminalAtlas5432Geometry
import TerminalAtlas5433Geometry
import TerminalAtlas5434Geometry
import TerminalAtlas5435Geometry
import TerminalAtlas5436Geometry
import TerminalAtlas5437Geometry
import TerminalAtlas5438Geometry
import TerminalAtlas5439Geometry
import TerminalAtlas5440Geometry
import TerminalAtlas5441Geometry
import TerminalAtlas5442Geometry
import TerminalAtlas5443Geometry
import TerminalAtlas5444Geometry
import TerminalAtlas5445Geometry
import TerminalAtlas5446Geometry
import TerminalAtlas5447Geometry
import TerminalAtlas5448Geometry
import TerminalAtlas5449Geometry
import TerminalAtlas5450Geometry
import TerminalAtlas5451Geometry
import TerminalAtlas5452Geometry
import TerminalAtlas5453Geometry
import TerminalAtlas5454Geometry
import TerminalAtlas5455Geometry
import TerminalAtlas5456Geometry
import TerminalAtlas5457Geometry
import TerminalAtlas5458Geometry
import TerminalAtlas5459Geometry
import TerminalAtlas5460Geometry
import TerminalAtlas5461Geometry
import TerminalAtlas5462Geometry
import TerminalAtlas5463Geometry
import TerminalAtlas5464Geometry
import TerminalAtlas5465Geometry
import TerminalAtlas5466Geometry
import TerminalAtlas5467Geometry
import TerminalAtlas5468Geometry
import TerminalAtlas5469Geometry
namespace Erdos132.Amalgamation
open Erdos132.Coverage Erdos132.Coverage.Catalogue Erdos132.PatternRestriction
set_option maxHeartbeats 0
set_option maxRecDepth 100000
private def parents : List Id := [5359,5360,5361,5362,5363,5364,5365,5366,5367,5368,5369,5370,5371,5372,5373,5374,5375,5376,5377,5378,5379,5380,5381,5382,5383,5384,5385,5386,5387,5388,5389,5390,5391,5392,5393,5394,5395,5396,5397,5398,5399,5400,5401,5402,5403,5404,5405,5406,5407,5408,5409,5410,5411,5412,5413,5414,5415,5416,5417,5418,5419,5420,5421,5422,5423,5424,5425,5426,5427,5428,5429,5430,5431,5432,5433,5434,5435,5436,5437,5438,5439,5440,5441,5442,5443,5444,5445,5446,5447,5448,5449,5450,5451,5452,5453,5454,5455,5456,5457,5458,5459,5460,5461,5462,5463,5464,5465,5466,5467,5468,5469]
private theorem exhaust : ∀ i : Id, sites i=6 → kept i=true → i∈parents := by decide +kernel
theorem seven_classified (d : Colouring 7 4) (actual : Realizable d) : HasRepresentative Kept d := by
  apply step six_classified _ d actual
  intro code membership r realization
  obtain ⟨j,size,same,tag⟩ := membership
  subst code
  have options := exhaust j size tag
  simp only [parents,List.mem_cons,List.not_mem_nil,or_false] at options
  rcases options with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact TerminalAtlas5359_physical r realization
  · exact TerminalAtlas5360_physical r realization
  · exact TerminalAtlas5361_physical r realization
  · exact TerminalAtlas5362_physical r realization
  · exact TerminalAtlas5363_physical r realization
  · exact TerminalAtlas5364_physical r realization
  · exact TerminalAtlas5365_physical r realization
  · exact TerminalAtlas5366_physical r realization
  · exact TerminalAtlas5367_physical r realization
  · exact TerminalAtlas5368_physical r realization
  · exact TerminalAtlas5369_physical r realization
  · exact TerminalAtlas5370_physical r realization
  · exact TerminalAtlas5371_physical r realization
  · exact TerminalAtlas5372_physical r realization
  · exact TerminalAtlas5373_physical r realization
  · exact TerminalAtlas5374_physical r realization
  · exact TerminalAtlas5375_physical r realization
  · exact TerminalAtlas5376_physical r realization
  · exact TerminalAtlas5377_physical r realization
  · exact TerminalAtlas5378_physical r realization
  · exact TerminalAtlas5379_physical r realization
  · exact TerminalAtlas5380_physical r realization
  · exact TerminalAtlas5381_physical r realization
  · exact TerminalAtlas5382_physical r realization
  · exact TerminalAtlas5383_physical r realization
  · exact TerminalAtlas5384_physical r realization
  · exact TerminalAtlas5385_physical r realization
  · exact TerminalAtlas5386_physical r realization
  · exact TerminalAtlas5387_physical r realization
  · exact TerminalAtlas5388_physical r realization
  · exact TerminalAtlas5389_physical r realization
  · exact TerminalAtlas5390_physical r realization
  · exact TerminalAtlas5391_physical r realization
  · exact TerminalAtlas5392_physical r realization
  · exact TerminalAtlas5393_physical r realization
  · exact TerminalAtlas5394_physical r realization
  · exact TerminalAtlas5395_physical r realization
  · exact TerminalAtlas5396_physical r realization
  · exact TerminalAtlas5397_physical r realization
  · exact TerminalAtlas5398_physical r realization
  · exact TerminalAtlas5399_physical r realization
  · exact TerminalAtlas5400_physical r realization
  · exact TerminalAtlas5401_physical r realization
  · exact TerminalAtlas5402_physical r realization
  · exact TerminalAtlas5403_physical r realization
  · exact TerminalAtlas5404_physical r realization
  · exact TerminalAtlas5405_physical r realization
  · exact TerminalAtlas5406_physical r realization
  · exact TerminalAtlas5407_physical r realization
  · exact TerminalAtlas5408_physical r realization
  · exact TerminalAtlas5409_physical r realization
  · exact TerminalAtlas5410_physical r realization
  · exact TerminalAtlas5411_physical r realization
  · exact TerminalAtlas5412_physical r realization
  · exact TerminalAtlas5413_physical r realization
  · exact TerminalAtlas5414_physical r realization
  · exact TerminalAtlas5415_physical r realization
  · exact TerminalAtlas5416_physical r realization
  · exact TerminalAtlas5417_physical r realization
  · exact TerminalAtlas5418_physical r realization
  · exact TerminalAtlas5419_physical r realization
  · exact TerminalAtlas5420_physical r realization
  · exact TerminalAtlas5421_physical r realization
  · exact TerminalAtlas5422_physical r realization
  · exact TerminalAtlas5423_physical r realization
  · exact TerminalAtlas5424_physical r realization
  · exact TerminalAtlas5425_physical r realization
  · exact TerminalAtlas5426_physical r realization
  · exact TerminalAtlas5427_physical r realization
  · exact TerminalAtlas5428_physical r realization
  · exact TerminalAtlas5429_physical r realization
  · exact TerminalAtlas5430_physical r realization
  · exact TerminalAtlas5431_physical r realization
  · exact TerminalAtlas5432_physical r realization
  · exact TerminalAtlas5433_physical r realization
  · exact TerminalAtlas5434_physical r realization
  · exact TerminalAtlas5435_physical r realization
  · exact TerminalAtlas5436_physical r realization
  · exact TerminalAtlas5437_physical r realization
  · exact TerminalAtlas5438_physical r realization
  · exact TerminalAtlas5439_physical r realization
  · exact TerminalAtlas5440_physical r realization
  · exact TerminalAtlas5441_physical r realization
  · exact TerminalAtlas5442_physical r realization
  · exact TerminalAtlas5443_physical r realization
  · exact TerminalAtlas5444_physical r realization
  · exact TerminalAtlas5445_physical r realization
  · exact TerminalAtlas5446_physical r realization
  · exact TerminalAtlas5447_physical r realization
  · exact TerminalAtlas5448_physical r realization
  · exact TerminalAtlas5449_physical r realization
  · exact TerminalAtlas5450_physical r realization
  · exact TerminalAtlas5451_physical r realization
  · exact TerminalAtlas5452_physical r realization
  · exact TerminalAtlas5453_physical r realization
  · exact TerminalAtlas5454_physical r realization
  · exact TerminalAtlas5455_physical r realization
  · exact TerminalAtlas5456_physical r realization
  · exact TerminalAtlas5457_physical r realization
  · exact TerminalAtlas5458_physical r realization
  · exact TerminalAtlas5459_physical r realization
  · exact TerminalAtlas5460_physical r realization
  · exact TerminalAtlas5461_physical r realization
  · exact TerminalAtlas5462_physical r realization
  · exact TerminalAtlas5463_physical r realization
  · exact TerminalAtlas5464_physical r realization
  · exact TerminalAtlas5465_physical r realization
  · exact TerminalAtlas5466_physical r realization
  · exact TerminalAtlas5467_physical r realization
  · exact TerminalAtlas5468_physical r realization
  · exact TerminalAtlas5469_physical r realization
private theorem bounds : ∀ j : Id, sites j=7 → kept j=true → 5471≤j.val ∧ j.val≤5506 := by decide +kernel
theorem seven_models (d : Colouring 7 4) (h : Realizable d) :
    ∃ j : Id, 5471≤j.val ∧ j.val≤5506 ∧ Nonempty (Embedding (packed 7 (codes j)) d) := by
  obtain ⟨code,⟨j,size,eq,tag⟩,e⟩ := seven_classified d h
  obtain ⟨lower,upper⟩ := bounds j size tag
  exact ⟨j,lower,upper,eq.symm ▸ e⟩
end Erdos132.Amalgamation
#print axioms Erdos132.Amalgamation.seven_classified
#print axioms Erdos132.Amalgamation.seven_models
