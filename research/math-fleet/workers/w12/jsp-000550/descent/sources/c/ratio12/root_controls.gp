fieldNext(1,12);
wpNext=varhigher("squareroot",x);
rsNext=vector(2^#ratNext,j,prod(i=1,#ratNext,if(bittest(j-1,i-1),ratNext[i],1)));
ctrlNext(t,m)={my(v=numerator(clead*t),w=denominator(clead*t),z=(v-w*thetaNext)/repsNext[1+m]);for(i=1,#rsNext,if(#nfroots(bnNext,wpNext^2-z/rsNext[i]),return(rsNext[i])));return(0);}
ttNext=[-1,0,1,-2,2,-1/2,1/2,4,-1/7,8/5,-8/9,12,15/11,-20/11,-22,-34/21,38/27,-34/43,52/17,-106/5,129/76];
for(i=1,#ttNext,print("KNOWN ",[ttNext[i],ctrlNext(ttNext[i],29),ctrlNext(ttNext[i],117)]));
