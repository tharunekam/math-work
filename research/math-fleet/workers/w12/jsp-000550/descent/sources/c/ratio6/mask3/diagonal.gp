stable6(f,pr,h)={my(v=idealval(pairnf,polcoef(f,0),pr));if(v==+oo,return(0));for(j=1,poldegree(f),if(idealval(pairnf,polcoef(f,j),pr)+j*h*pr[3]<=v+if(pr[1]==2,2*pr[3],0),return(0)));return(1);}
P7s=idealprimedec(pairnf,7);ct7=vector(#P7s,j,ctxB(P7s[j]));
diag6(rv,t,h)={my(sflag=1,bit=0,fs=subst(if(rv,x^4*subst(Vmon,x,3/x),subst(Vmon,x,3*x))/dgoal,x,x+t),chi=vector(3,k,vector(#ct7,j,!sqB(ch6[k],ct7[j]))));
 for(j=1,#ct7,my(pr=ct7[j][1]);if(stable6(fs,pr,h)&&!sqB(polcoef(fs,0),ct7[j]),print("NO7 ",[rv,t,h]);return());
 for(k=1,3,if(!chi[k][j],next);my(fn=if(rv,3-aa6[k]*x,3*x-aa6[k]),fd=if(rv,3-base6[k]*x,3*x-base6[k]));fn=subst(fn,x,x+t);fd=subst(fd,x,x+t);
 if(stable6(fn,pr,h)&&stable6(fd,pr,h),if(nfhilbert(pairnf,ch6[k],polcoef(fn,0)/polcoef(fd,0),pr)<0,bit=bitxor(bit,2^(k-1))),sflag=0)));
 if(sflag,print("BRAUER7 ",[rv,t,h,bit]);return());if(h>=6,error("insufficient valuation precision"));for(a=0,6,diag6(rv,t+a*7^h,h+1));
}
for(i=1,3,diag6(0,[0,2,4][i],1));diag6(1,0,1);
for(i=1,3,print("REAL CHARACTER ",[mask6[i],nfeltsign(pairnf,ch6[i])]));
