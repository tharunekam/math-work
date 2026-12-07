import FieldAtlas5359To5366
import FieldAtlas5367To5374
import FieldAtlas5375To5382
import FieldAtlas5383To5390
import FieldAtlas5391To5398
import FieldAtlas5399To5406
import FieldAtlas5407To5414
import FieldAtlas5415To5422
import FieldAtlas5423To5430
import FieldAtlas5431To5438
import FieldAtlas5439To5446
import FieldAtlas5447To5454
import FieldAtlas5455To5462
import FieldAtlas5463To5469
import FieldAtlas5471To5478
import FieldAtlas5479To5486
import FieldAtlas5487To5494
import FieldAtlas5495To5502
import FieldAtlas5503To5506
import FieldAtlas5507To5514
import FieldAtlas5515To5520
import FieldAtlas5521To5524

namespace Erdos132.FieldTables.CatalogueWord
open Erdos132.Coverage.Catalogue (Id)

theorem residual_or_excluded {n : Nat} {j : Id} (which : Listed n j) :
    Residual j ∨ GlobalRootExcluded n (word n j) := by
  rcases which with ⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩|⟨rfl,lo,hi⟩
  · by_cases cap0 : j.val≤5366
    · exact block_5359 j (by omega) cap0
    by_cases cap1 : j.val≤5374
    · exact block_5367 j (by omega) cap1
    by_cases cap2 : j.val≤5382
    · exact block_5375 j (by omega) cap2
    by_cases cap3 : j.val≤5390
    · exact block_5383 j (by omega) cap3
    by_cases cap4 : j.val≤5398
    · exact block_5391 j (by omega) cap4
    by_cases cap5 : j.val≤5406
    · exact block_5399 j (by omega) cap5
    by_cases cap6 : j.val≤5414
    · exact block_5407 j (by omega) cap6
    by_cases cap7 : j.val≤5422
    · exact block_5415 j (by omega) cap7
    by_cases cap8 : j.val≤5430
    · exact block_5423 j (by omega) cap8
    by_cases cap9 : j.val≤5438
    · exact block_5431 j (by omega) cap9
    by_cases cap10 : j.val≤5446
    · exact block_5439 j (by omega) cap10
    by_cases cap11 : j.val≤5454
    · exact block_5447 j (by omega) cap11
    by_cases cap12 : j.val≤5462
    · exact block_5455 j (by omega) cap12
    exact block_5463 j (by omega) hi
  · by_cases cap0 : j.val≤5478
    · exact block_5471 j (by omega) cap0
    by_cases cap1 : j.val≤5486
    · exact block_5479 j (by omega) cap1
    by_cases cap2 : j.val≤5494
    · exact block_5487 j (by omega) cap2
    by_cases cap3 : j.val≤5502
    · exact block_5495 j (by omega) cap3
    exact block_5503 j (by omega) hi
  · by_cases cap0 : j.val≤5514
    · exact block_5507 j (by omega) cap0
    exact block_5515 j (by omega) hi
  · exact block_5521 j lo hi

end Erdos132.FieldTables.CatalogueWord
#print axioms Erdos132.FieldTables.CatalogueWord.residual_or_excluded
