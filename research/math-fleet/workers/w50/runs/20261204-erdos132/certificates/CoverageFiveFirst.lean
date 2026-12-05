module
public import CoverageCatalogue
public import CoverageRooted
public section
namespace Erdos132.Coverage.ShardN5P1R0S16
open Erdos132.Coverage Erdos132.Coverage.Catalogue
abbrev P := 1024

theorem block_4_0 : Batch.Range sites codes (eligible 5) 4 P 0 4 :=
  Batch.sound (by decide) sites codes (eligible 5) 4 P [1026820716148817920, 1026820720461611040, 945755926885826681, 662029150361485433] 0 (by decide)
theorem block_4_4 : Batch.Range sites codes (eligible 5) 4 P 4 4 :=
  Batch.sound (by decide) sites codes (eligible 5) 4 P [1026820716166709280, 1013309929597173809, 945755926881894531, 662029150357553283] 4 (by decide)
theorem block_4_8 : Batch.Range sites codes (eligible 5) 4 P 8 4 :=
  Batch.sound (by decide) sites codes (eligible 5) 4 P [945755922590924921, 945755922587975811, 1013309920523714682, 337769985491599563] 8 (by decide)
theorem block_4_12 : Batch.Range sites codes (eligible 5) 4 P 12 4 :=
  Batch.sound (by decide) sites codes (eligible 5) 4 P [662029146066583673, 662029146063634563, 351280784373711051, 797137138409930874] 12 (by decide)
theorem block_8_0 : Batch.Range sites codes (eligible 5) 4 P 0 8 :=
  Batch.join block_4_0 block_4_4
theorem block_8_8 : Batch.Range sites codes (eligible 5) 4 P 8 8 :=
  Batch.join block_4_8 block_4_12
theorem block_16_0 : Batch.Range sites codes (eligible 5) 4 P 0 16 :=
  Batch.join block_8_0 block_8_8
#print axioms block_16_0

end Erdos132.Coverage.ShardN5P1R0S16
