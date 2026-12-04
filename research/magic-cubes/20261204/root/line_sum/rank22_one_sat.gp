emit(b,G)={my(E=ellinit([0,0,0,0,-432*b^2]),v,M=ellminimalmodel(E,&v));print1("d",b);for(i=1,5,print1(" ",M[i]));print1(" ",#G);foreach(G,Q,my(q=ellchangepoint(Q,v),z=lcm(denominator(q[1]),denominator(q[2])));print1(" ",z*q[1]," ",z*q[2]," ",z));print();};
emit(11104984659364174980538241663576489242001000853600710879583806712151,[[5648666286113280531263779915136924747214118668,-356314317832614876911661999674300566102081659997868864303435579721660]]);
quit;
