\\ Use an independent coefficient recurrence, independently moved reference points, and a different scalar.
read("even.gp");read("bad2_cells.gp");initEven(0);
pPrec=2700;smallO=O(2^pPrec);fReview=fEven;
chooseY(f,t,target,k)={my(w);if(!issquare(subst(f,x,t),&w),return([]));if(valuation(w-target,2)<k,w=-w);if(valuation(w-target,2)<k,return([]));return([w]);}
aa=[1+2^11+smallO,2^10+smallO];
bb=vector(2,i,chooseY(fReview,aa[i],3,5)[1]);
baseReview=pairEven(aa[1],bb[1],aa[2],bb[2],0);
mulReview=864;
tinyInt(a,b,d) = {
 my(n=31,coef=vector(7,j,polcoef(subst(fReview,x,a+d*x)/b^2,j-1)),v=vector(n),z1=0,z2=0);
 if(valuation(coef[1]-1,2)<100,error("reference ordinate"));coef[1]=1;v[1]=1;
 for(k=1,n-1,v[k+1]=-sum(i=1,min(6,k),(2*k-i)*coef[i+1]*v[k-i+1])/(2*k));
 for(k=0,n-1,z1+=v[k+1]/(k+1);z2+=v[k+1]/(k+2));
 return([d*z1/b,(a*d*z1+d^2*z2)/b]);
}
minReport=+oo;
reviewLog(P)={
 my(A=sumEven(multEven(P,mulReview),baseReview),rs=polrootspadic(A[1],2,180));if(#rs!=2,error("Abel chart must split"));
 if(valuation(rs[1]-aa[1],2)<2,rs=Vecrev(rs));
 my(v=[0,0]);for(i=1,2,my(d=rs[i]-aa[i],Y=subst(A[2],x,rs[i]));if(valuation(d,2)<2||valuation(Y-bb[i],2)<3,error("reference disk"));v+=tinyInt(aa[i],bb[i],d));
 v/=mulReview;my(pr=vecmin(vector(2,i,padicprec(v[i],2))));if(pr<12,error("lost output bits"));minReport=min(pr,minReport);
 return(vector(2,i,lift(v[i]+O(2^7))));
}
{
my(gens=[[-1,9],[1,3],[2,30]]);
print("GENERATORS ",vector(4,i,reviewLog(if(i<=3,knownEven(gens[i][1]+smallO,gens[i][2]+smallO),vector(2,k,infEven()[k]*(1+smallO))))));
for(i=1,#disks2J,my(row=disks2J[i],iv=row[1],ts,ws=[],f=if(iv,fReview,dOrig));
 for(j=0,7,ts=row[2]+(7-j)*256+2^25+smallO;ws=chooseY(f,ts,row[3],8);if(#ws,break));
 if(!#ws,error("missing signed center"));
 my(P=if(iv,knownEven(1/ts,ws[1]/ts^3),knownEven(ts,ws[1])));
 print("DYADIC ",[row,reviewLog(P)]));
print("MIN ABSOLUTE PRECISION ",minReport);
}
