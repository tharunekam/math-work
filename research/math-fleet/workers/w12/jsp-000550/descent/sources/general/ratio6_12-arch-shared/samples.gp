ptsL=List();
for(v=1,60,for(u=-100,100,if(gcd(u,v)==1&&u!=3*v,my(z,t=u/v);if(issquare(subst(dOrig,x,t),&z),listput(ptsL,[t,z]);listput(ptsL,[t,-z])))));
ptsH=Vec(ptsL);
{
for(i=1,#ptsH,for(j=1,i-1,if(ptsH[i][1]!=ptsH[j][1],
 my(s=1/(ptsH[i][1]-3),t=1/(ptsH[j][1]-3),A=pairEven(s,s^3*ptsH[i][2],t,t^3*ptsH[j][2],0),uu=primitiveRat(A),vv=[]);
 iferr(vv=primitiveRat(dblEven(A)),err,vv=[]);if(#uu&&#vv,print("SAMPLE ",[uu,vv])))));
}
