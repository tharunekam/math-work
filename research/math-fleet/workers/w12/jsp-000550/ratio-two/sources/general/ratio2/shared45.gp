\\ The actual common nonzero 2-torsion field for the two ratio-2 elliptic curves.
\\ Build a smaller primitive element via the same four conjugate roots on the reduced sextic.
quartres(f)={my(a=polcoef(f,3),b=polcoef(f,2),c=polcoef(f,1),d=polcoef(f,0));return(x^3-b*x^2+(a*c-4*d)*x-(a^2*d+c^2-4*b*d));}
smallfact=nffactor(pairnf,rsix);
if(matsize(smallfact)!=[2,2]||poldegree(smallfact[2,1])!=4,error("small quartic absent"));
rsmall=quartres(smallfact[2,1]);rbig=quartres(Vpair);
if(#nfroots(pairnf,rsmall)||#nfroots(pairnf,rbig),error("reducible resolvent"));
print("Start relative discriminant ",getwalltime());
rel45=rnfdisc(pairnf,rsmall); disc45=pairnf.disc^3*idealnorm(pairnf,rel45[1]);
print("RELATIVE DISCRIMINANT NORM ",idealnorm(pairnf,rel45[1])," factor ",factor(idealnorm(pairnf,rel45[1])));
print("ABSOLUTE DISCRIMINANT ",disc45," factor ",factor(disc45));
abs45=rnfequation(pairnf,rsmall,1); p45=abs45[1]; Femb45=abs45[2]; zeta45=Mod(x,p45)-abs45[3]*Femb45;
print("ABSOLUTE POLYNOMIAL ",p45);
if(poldegree(p45)!=45 || subst(pairpoly,y,Femb45)!=0,error("bad absolute polynomial"));
to45(v)=subst(lift(v),y,Femb45);
if(sum(k=0,3,to45(polcoef(rsmall,k))*zeta45^k),error("small root failure"));
print("absolute-model coefficient digits ",#Str(vecmax(abs(Vec(p45))))," real roots ",polsturm(p45));
\\ Recover the resolvent root on the original sextic exactly, without factoring a degree-45 polynomial over itself.
smquart=smallfact[2,1];
pairS=-to45(polcoef(smquart,3));pairP=to45(polcoef(smquart,2))-zeta45;
dl=(-2*to45(polcoef(smquart,1))-pairS*zeta45)/(4*pairP-pairS^2);
cl=(zeta45-dl*pairS)/2;
vs45=varhigher("sum45",x); ss45=Mod(vs45,vs45^2-pairS*vs45+pairP);
vr45=varhigher("root45",vs45); rr45=Mod(vr45,vr45^2-ss45*vr45+cl+dl*ss45);
phi45=subst(lift(theta2),x,rr45); prphi45=norm(phi45);
bigroot45=trace(prphi45);
if(sum(k=0,3,to45(polcoef(rbig,k))*bigroot45^k),error("original resolvent evaluation"));
for(i=1,2,my(dat=qtwo[i],t0=dat[1],de=dat[2],ec=dat[5],r=-(bigroot45+to45(t0*polcoef(Vpair,3)+2*t0^2))/to45(de));if(r^3+to45(ec.a2)*r^2+to45(ec.a4)*r+to45(ec.a6),error("torsion embedding"));print("verified common E[2] root at class ",if(i==1,4,7)));
