# GAP 4 with PrimGrp. The primgrp dataset checked for degree 133 is v4.0.3.
LoadPackage("primgrp");
for d in [7,19,133] do
  Print("degree ",d,"\n");
  for i in [1..NrPrimitiveGroups(d)] do
    g:=PrimitiveGroup(d,i);
    Print(i,"  ",Name(g),"  transitivity=",Transitivity(g),"\n");
  od;
od;
