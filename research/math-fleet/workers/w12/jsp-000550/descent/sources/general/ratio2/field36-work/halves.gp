halfE43(ee,pt)={
 my(q4=x^4-ee.b4*x^2-2*ee.b6*x-ee.b8-pt[1]*(4*x^3+ee.b2*x^2+2*ee.b4*x+ee.b6),r=nfroots(pairnf,q4));
 for(j=1,#r,my(ys=nfroots(pairnf,x^2-(r[j]^3+ee.a2*r[j]^2+ee.a4*r[j]+ee.a6)));
 for(h=1,#ys,my(pp=[r[j],ys[h]]);if(ellmul(ee,pp,2)==pt,return(pp))));
 return([])
}
encH(v)={my(z=lift(v),u=vector(15,j,polcoef(z,j-1)),d=denominator(u));return([d,u*d]);}
hs43=vector(2,k,List());
{
 for(i=1,2,my(ee=qtwo[i][5],mm=if(i==1,[1,2,5],[1,2,5,9,16]));
 for(j=1,#mm,my(mask=mm[j],pp=[0]);for(k=1,#ellcontrols2[i],if(bittest(mask,k-1),pp=elladd(ee,pp,ellcontrols2[i][k])));
 my(h=if(j==1,pp,halfE43(ee,pp)));
 print("HALVE ",[i,mask,j==1,#h]);if(#h,listput(hs43[i],h);print("COORD ",[i,mask,encH(h[1]),encH(h[2])]))));
}
