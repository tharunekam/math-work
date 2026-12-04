qs=apply(eval,readstr("shift_local_twists.tsv"));
{foreach(qs,q,my(E=ellinit([0,0,0,0,-432*q^2]),t=elltors(E),rank=ellrank(E));print("Fermat twist ",q," rank ",rank," rational torsion ",t));}
quit;
