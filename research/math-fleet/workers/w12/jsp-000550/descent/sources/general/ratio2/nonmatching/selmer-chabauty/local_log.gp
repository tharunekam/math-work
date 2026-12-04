\\ Local precision is in uniformizer units. Each ball is [center, absolute precision].
shortc(v)={if(!v,return(0));my(q=max(0,ceil(-idealval(pairnf,v,actP)/actP.e)),w=nfalgtobasis(pairnf,v*2^q*actId),d=denominator(w),n=valuation(d,2),m=2^actBits);if(n>900,error("too many projection bits"));my(z=lift(Mod(d/2^n,m)^(-1)*Mod((d*w)/2^n,m)));return(nfbasistoalg(pairnf,z)/2^q);}
crtStart(ki,bits)={actI=ki;actP=kp[ki];actBits=bits;my(f=Mat([kp[1],1024*kp[1].e;kp[2],1024*kp[2].e]));actId=nfbasistoalg(pairnf,idealchinese(pairnf,f,if(ki==1,[1,0],[0,1])));}
sqrtL(v)={my(P=actP,e=P.e,pi=nfbasistoalg(pairnf,P[2]),n=idealval(pairnf,v,P),u=v/pi^n,lgs=ideallog(pairnf,u,actStar),z=1);if(n%2,error("odd initial valuation"));
 for(k=1,#lgs,my(d=actStar.cyc[k],h=if(d%2,lift(Mod(lgs[k],d)/2),if(lgs[k]%2,error("not square"));lgs[k]/2));z*=nfbasistoalg(pairnf,actStar.gen[k])^h);z=shortc(z);
 for(k=1,10,my(w=idealval(pairnf,z^2-u,P));if(w>=e*72,break);if(w<=2*e,error("bad Newton seed"));z=shortc((z+u/z)/2));if(idealval(pairnf,z^2-u,P)<70*e,error("not enough precision in dyadic root"));return(shortc(z*pi^(n/2)));}
be(z)=[z,1000000];
bc(z,k)={my(q=if(z,max(0,ceil(-idealval(pairnf,z,actP)/actP.e)),0),lim=actP.e*(actBits-q),a=shortc(z));if(idealval(pairnf,z-a,actP)<lim||idealval(pairnf,a,kp[3-actI])<(actBits-q)*kp[3-actI].e,error("CRT round"));return([a,min(k,lim)]);}
bv(a)=min(idealval(pairnf,a[1],actP),a[2]);
ba(a,b)=bc(a[1]+b[1],min(a[2],b[2]));
bn(a)=[-a[1],a[2]];
bs(a,b)=ba(a,bn(b));
bm(a,b)=bc(a[1]*b[1],min(a[2]+bv(b),b[2]+bv(a)));
bi(a)={my(v=idealval(pairnf,a[1],actP));if(v>=a[2],error("interval contains zero divisor"));return(bc(1/a[1],a[2]-2*v));}
bd(a,b)=bm(a,bi(b));
bfind(v)={my(z=sqrtL(v),h=idealval(pairnf,z,actP),err=idealval(pairnf,z^2-v,actP));if(err<=2*h+2*actP.e,error("square root branch not proved"));return(bc(z,err-h-actP.e));}
twiceB(E,Q)={my(X=Q[1],Y=Q[2],v=ba(ba(bm(be(2),Y),bm(be(E.a1),X)),be(E.a3)),m=bd(ba(bs(bm(be(3),bm(X,X)),bm(be(E.a1),Y)),ba(bm(be(2*E.a2),X),be(E.a4))),v),xx=bs(bs(ba(bm(m,m),bm(be(E.a1),m)),be(E.a2)),bm(be(2),X)));return([xx,bs(bs(bs(bm(m,bs(X,xx)),Y),bm(be(E.a1),xx)),be(E.a3))]);}
addB(E,P,Q)={my(X=P[1],Y=P[2],m=bd(bs(Y,Q[2]),bs(X,Q[1])),xx=bs(bs(bs(ba(bm(m,m),bm(be(E.a1),m)),be(E.a2)),X),Q[1]));return([xx,bs(bs(bs(bm(m,bs(X,xx)),Y),bm(be(E.a1),xx)),be(E.a3))]);}
logB(E,Q)={my(N=2^9*315,n=N,A=Q,R=[],v);while(n,if(n%2,R=if(#R,addB(E,R,A),A));n\=2;if(n,A=twiceB(E,A)));my(s=bn(bd(R[1],R[2])),h=bv(s),e=actP.e,lg=be(0),t=s);if(h<4*e,error("outside formal disc"));for(j=1,18,lg=ba(lg,bm(be(polcoef(actLog,j)),t));t=bm(t,s));lg[2]=min(lg[2],57*e);lg=bd(lg,be(N));if(lg[2]<16*e,error("certified precision insufficient ",[actI,lg[2]/e]));return(lg);}
