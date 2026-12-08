import MidpointLeaf01
import MidpointLeaf02
import MidpointLeaf03
import MidpointLeaf04
import MidpointLeaf05
import MidpointLeaf06
import MidpointLeaf07
import MidpointLeaf08
import MidpointLeaf09
import MidpointLeaf10
import MidpointLeaf11
import MidpointLeaf12
import MidpointLeaf13
import MidpointLeaf14

namespace MidpointRigidity

theorem assemble_R1_H2_R1_H2_R1_H1_R1_H2_R1 : OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1_H2_R1.main AssembledMidpointLeaf11.OMA.solution AssembledMidpointLeaf12.OMA.solution

theorem assemble_R1_H2_R1_H1_R1_H4_R1 : OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1.H4 :=
  OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1_H4_R1.main AssembledMidpointLeaf06.OMA.solution AssembledMidpointLeaf07.OMA.solution AssembledMidpointLeaf08.OMA.solution AssembledMidpointLeaf09.OMA.solution

theorem assemble_R1_H2_R1_H2_R1_H1_R1 : OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1.H1 :=
  OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1_H1_R1.main AssembledMidpointLeaf10.OMA.solution assemble_R1_H2_R1_H2_R1_H1_R1_H2_R1

theorem assemble_R1_H2_R1_H1_R1 : OMA.R_arxiv_2609_07551_R1_H2_R1.H1 :=
  OMA.R_arxiv_2609_07551_R1_H2_R1_H1_R1.main AssembledMidpointLeaf03.OMA.solution AssembledMidpointLeaf04.OMA.solution AssembledMidpointLeaf05.OMA.solution assemble_R1_H2_R1_H1_R1_H4_R1

theorem assemble_R1_H2_R1_H2_R1 : OMA.R_arxiv_2609_07551_R1_H2_R1.H2 :=
  OMA.R_arxiv_2609_07551_R1_H2_R1_H2_R1.main assemble_R1_H2_R1_H2_R1_H1_R1 AssembledMidpointLeaf13.OMA.solution

theorem assemble_R1_H1_R1 : OMA.R_arxiv_2609_07551_R1.H1 :=
  OMA.R_arxiv_2609_07551_R1_H1_R1.main AssembledMidpointLeaf01.OMA.solution AssembledMidpointLeaf02.OMA.solution

theorem assemble_R1_H2_R1 : OMA.R_arxiv_2609_07551_R1.H2 :=
  OMA.R_arxiv_2609_07551_R1_H2_R1.main assemble_R1_H2_R1_H1_R1 assemble_R1_H2_R1_H2_R1

theorem euclidean_midpoint_rigidity : type_of% @OMA.S_arxiv_2609_07551.main :=
  OMA.R_arxiv_2609_07551_R1.main assemble_R1_H1_R1 assemble_R1_H2_R1 AssembledMidpointLeaf14.OMA.solution

end MidpointRigidity

#print axioms MidpointRigidity.euclidean_midpoint_rigidity
