prelude
import NineQuartetTenCover
import FiveQuartets
namespace Erdos132.NineQuartetCensus

def tenExample331 : Covers := ⟨[519680],[0]⟩

theorem five_quartets_cover : example331.tenChecked tenExample331=true := by decide +kernel
#print axioms five_quartets_cover
end Erdos132.NineQuartetCensus
