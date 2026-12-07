prelude
import FirstRed64Seed
import FirstRed68Seed
import FirstRed74Seed
import FirstRed78Seed
import FirstRed80Seed
import FirstRed82Seed
import AllInitialEvensBlueSeed

namespace OMA.GreenP110Replay

theorem H3_from_geometry :
    OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 :=
  OMA.W315FirstRed.SourceH3.from_closed
    FirstRed64_seed FirstRed68_seed FirstRed74_seed FirstRed78_seed
    FirstRed80_seed FirstRed82_seed AllInitialEvensBlue_seed

#print axioms OMA.GreenP110Replay.H3_from_geometry
end OMA.GreenP110Replay
