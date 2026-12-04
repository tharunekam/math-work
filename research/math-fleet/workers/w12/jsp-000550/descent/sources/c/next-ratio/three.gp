fieldNext(1,3);
wpNext=varhigher("squareroot",x);
rsNext=vector(2^#ratNext,j,prod(i=1,#ratNext,if(bittest(j-1,i-1),ratNext[i],1)));
ctrlNext(t,m)={my(v=numerator(clead*t),w=denominator(clead*t),z=(v-w*thetaNext)/repsNext[1+m]);for(i=1,#rsNext,if(#nfroots(bnNext,wpNext^2-z/rsNext[i]),return(rsNext[i])));return(0);}
ttNext=[-1,0,1,-2,2,-1/2,1/2,3,-5,1/5,-7/3,11/7,11/9,-29/5,17/38];
for(i=1,#ttNext,print("KNOWN ",[ttNext[i],ctrlNext(ttNext[i],8)]));
forprime(p=7,113,my(r=locNext(p,1,[8]));if(!#r,break));
