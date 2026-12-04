\\ The degree-ten polynomial is independently constructed/certified by the degree-ten audit.
default(realprecision,800);
ten10=x^10-5*x^8-100*x^7-235*x^6-300*x^5+405*x^4+1270*x^3-70*x^2-750*x-270;
inn6=x^6+10*x^4-10*x^3+4*x+10;
out6=x^6-2*x^5-165*x^4+10*x^3+1955*x^2+732*x-7659;
par15=x^15-5*x^14-5*x^13+85*x^12-20*x^11+4*x^10-2760*x^9+15240*x^8-40540*x^7+67340*x^6-73336*x^5+49400*x^4-14440*x^3-6280*x^2+6900*x-2124;
met15=x^15-5*x^14-50*x^13+430*x^12-660*x^11-3614*x^10+16130*x^9-1820*x^8-175445*x^7+625815*x^6-738038*x^5-1602420*x^4+8596460*x^3-17809860*x^2+20258820*x-10496412;
encB(z,n)={my(v=vector(n,i,polcoef(lift(z),i-1)),d=denominator(v));return([d,d*v]);}
fieldB(name,f,prec)={
 my(n=poldegree(f),nf=nfinit(f),b=bnfinit(nf,1),fu=b.fu,rr=polroots(f),roots=List(),rootprec=10^prec);
 for(i=1,#rr,if(imag(rr[i])>=0,listput(roots,[round(real(rr[i])*rootprec),round(imag(rr[i])*rootprec)])));
 if(#roots!=sum(i=1,2,nf.sign[i]),error("embedding mismatch"));
 print("DATA ",[name,Vec(Vecrev(f)),nf.disc,nf.sign,b.no,b.tu[1],b.tu[2],vector(#fu,i,encB(fu[i],n)),prec,Vec(roots)]);
 print("BNFREG ",name," ",b.reg);
}
fieldB("point",inn6,600);fieldB("outer",out6,600);fieldB("ten",ten10,600);fieldB("pair",par15,600);fieldB("matching",met15,600);
