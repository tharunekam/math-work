fieldNext(1,12);k12=[29,117];
for(i=1,4,my(p=[11,13,71,401][i]);k12=locNext(p,if(p<=13,2,1),k12));forprime(p=7,251,if(!setsearch(sNext,p),k12=locNext(p,1,k12)));print("FINAL ",k12);
