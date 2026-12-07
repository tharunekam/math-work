import {readFileSync} from "node:fs";
const tab=JSON.parse(readFileSync(new URL("unrestricted_eight_thirds_prices.json",import.meta.url),"utf8"));
const abs=a=>a<0n?-a:a;
function gcd(a,b){a=abs(a);while(b){const t=a%b;a=b;b=t;}return a;}
function Q(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}if(d===0n)throw Error("zero denominator");const g=gcd(n,d);return[n/g,d/g];}
const qp=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),qm=(a,b)=>Q(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),qt=(a,b)=>Q(a[0]*b[0],a[1]*b[1]),qd=(a,b)=>Q(a[0]*b[1],a[1]*b[0]),qs=a=>qt(a,a),qi=a=>Q(a[1],a[0]),qn=a=>[-a[0],a[1]],qf=(n,a)=>Q(BigInt(n)*a[0],a[1]),lt=(a,b)=>a[0]*b[1]<b[0]*a[1],min=(a,b)=>lt(a,b)?a:b,max=(a,b)=>lt(a,b)?b:a,cl=(a,l,h)=>max(l,min(h,a)),z0=Q(0),o1=Q(1),qsum=(...v)=>v.reduce(qp),num=a=>Number(a[0])/Number(a[1]),mid=(a,b)=>qt(qp(a,b),Q(1,2));
const SCALE=1n<<64n,ceil=(a,b)=>(a+b-1n)/b;
function quant(a){let n=SCALE*a[0];return[n/a[1],n%a[1]?1n:0n];}
function con(q){const [c,e]=quant(q);return[c,0n,0n,0n,0n,0n,e];}
function variable(l,h,i){const [c,e]=quant(mid(l,h)),[r,f]=quant(qt(qm(h,l),Q(1,2)));const v=[c,0n,0n,0n,0n,0n,e+f];v[i+1]=r;return v;}
const plus=(a,b)=>a.map((v,j)=>v+b[j]),neg=a=>a.map((v,j)=>j===6?v:-v),sub=(a,b)=>plus(a,neg(b)),rad=a=>abs(a[1])+abs(a[2])+abs(a[3])+abs(a[4])+abs(a[5])+a[6],sum=(...a)=>a.reduce(plus);
function mul(a,b){const v=[a[0]*b[0],...a.slice(1,6).map((x,i)=>x*b[0]+b[i+1]*a[0])],round=v.reduce((q,n)=>q+(n%SCALE?1n:0n),0n);return [...v.map(n=>n/SCALE),round+ceil(abs(a[0])*b[6]+abs(b[0])*a[6]+rad(a)*rad(b),SCALE)];}
function inv(a){const c=a[0],r=rad(a);if(c<=r)throw Error("affine reciprocal crosses zero");const u=SCALE*SCALE,cs=c*c,rem=[u%c,...a.slice(1,6).map(v=>(u*v)%cs)].reduce((q,x)=>q+(x?1n:0n),0n);return[u/c,...a.slice(1,6).map(v=>-(u*v/cs)),rem+ceil(u*(a[6]*(c-r)+r*r),cs*(c-r))];}
const sc=(q,a)=>mul(con(q),a),sq=a=>mul(a,a),C=n=>con(Q(n)),aff1=C(1),axis=(a,k)=>{let s=a[0];for(let i=0;i<5;i++)s+=(k&(1<<i))?a[i+1]:-a[i+1];return s;};
function stripInt(p,c,b,e,lo,hi,w0,w1){
 const val=(d,x)=>{const [dn,dd]=d,[xn,xd]=x,DD=dd*dd,XX=xd*xd;return[(p*dd-c*dn)*dn*XX+(b*xd-e*xn)*xn*DD,DD*XX];};
 let best=null;const take=(d,x)=>{const v=val(d,x);best=best===null?v:max(best,v);};
 if(c>=0n&&e>0n){const d=cl(c?Q(p,2n*c):p>=0n?hi:lo,lo,hi);take(d,cl(Q(b,2n*e),qm(d,w1),qm(d,w0)));}
 else for(const d of [lo,hi]){take(d,qm(d,w0));take(d,qm(d,w1));if(e>0n)take(d,cl(Q(b,2n*e),qm(d,w1),qm(d,w0)));}
 if(c+e>0n)for(const w of [w0,w1]){const d=cl(Q((p+b)*w[1]+2n*e*w[0],2n*(c+e)*w[1]),lo,hi);take(d,qm(d,w));}
 return best;
}

function affineBound(box,p){
 let [[al,au],[bl,bu],[zl,zu],[rl,ru],[tl,tu]]=box;bu=min(bu,au);al=max(al,bl);if(lt(au,al)||lt(bu,bl))return null;
 const [w,la,de,ua,ub]=p.map(v=>Q(Math.round(v*40),40));
 if(!lt(z0,w)||!lt(w,o1)||lt(de,z0)||lt(la,de)||lt(o1,la)||!lt(z0,ua)||!lt(z0,ub))throw Error("invalid prices");
 const ww=qm(o1,w),l=qm(o1,la),am=qm(al,o1),AM=qm(au,o1),bm=qm(bl,o1),BM=qm(bu,o1),tLo=qp(qm(qt(am,bm),o1),zl),tHi=qp(qm(qt(AM,BM),o1),zu);
 if(lt(tHi,Q(1,50)))return null;
 const taLo=max(Q(1,100),qt(tLo,tl)),taHi=qt(tHi,tu),tbLo=max(Q(1,100),qt(tLo,qm(o1,tu))),tbHi=qt(tHi,qm(o1,tl));
 if(lt(taHi,Q(1,100))||lt(tbHi,Q(1,100)))return null;
 const zAL=qt(zl,rl),zAH=qt(zu,ru),zBL=qt(zl,qm(o1,ru)),zBH=qt(zu,qm(o1,rl)),eta=min(qd(ua,AM),qd(ub,BM)),price=qf(6,qm(la,de));
 function pay(u,R){const x=qt(price,R);return !lt(u,x)?z0:!lt(qf(2,u),x)?qd(qm(x,u),qs(R)):qd(qs(price),qf(4,u));}
 const rc=z=>min(Q(5,6),qp(Q(3,8),qt(Q(4,3),z)));
 const pA=qt(AM,pay(ub,rc(zBH))),pB=qt(BM,pay(ua,rc(zAH)));
 function bounds(au,bl,bu,zL,zH,U,Lo,Hi){
 const dl=qd(qs(zL),au),dh=qt(zH,max(z0,min(o1,qm(Q(2),qd(Q(2,3),U))))),ow=qt(qm(bl,o1),Q(1,100));if(lt(dh,dl)||!lt(z0,dh))return null;
 const mex=qm(au,qd(qs(zL),dh));if(!lt(z0,mex))return null;
 const cap=min(qm(qt(qm(bu,o1),Hi),qd(qs(Lo),mex)),qt(Q(1,4),qt(au,qs(qm(bu,o1)))));return lt(cap,ow)?null:[dl,dh,ow,cap];
 }
 const HA=bounds(au,bl,bu,zAL,zAH,ru,taLo,taHi),HB=bounds(bu,al,au,zBL,zBH,qm(o1,rl),tbLo,tbHi);if(!HA||!HB)return null;
 const [A,B,Z,r,t]=[[al,au],[bl,bu],[zl,zu],[rl,ru],[tl,tu]].map(([a,b],i)=>variable(a,b,i)),P=mul(A,B),ip=inv(P),sA=sub(A,aff1),sB=sub(B,aff1),TT=sum(mul(sA,sB),C(-1),Z),TA=mul(TT,t),TB=mul(TT,sub(aff1,t)),ZA=mul(Z,r),ZB=mul(Z,sub(aff1,r));
 const ca=plus(con(la),sc(l,sB)),cb=plus(con(la),sc(l,sA)),uA=sub(con(ua),sc(qt(eta,Q(1,100)),inv(sB))),uB=sub(con(ub),sc(qt(eta,Q(1,100)),inv(sA))),zprod=mul(ZA,ZB);
 const g0=sum(mul(sub(aff1,sc(Q(2),inv(A))),mul(ZA,sub(TA,ZA))),mul(sub(aff1,sc(Q(2),inv(B))),mul(ZB,sub(TB,ZB))),sc(Q(2),mul(sub(sub(aff1,inv(A)),inv(B)),zprod)));
 const vp=qt(Q(9,8),qs(de));
 let c0=sum(mul(ca,sub(sc(Q(4),ZB),sc(Q(2),ZA))),mul(cb,sub(sc(Q(4),ZA),sc(Q(2),ZB))),sc(qf(6,l),zprod),sc(qf(-3,de),g0),sc(qn(vp),plus(sc(qi(w),sq(ZA)),sc(qi(ww),sq(ZB)))),sc(qn(eta),sub(mul(TA,TB),con(Q(1,10000)))));
 function side(A,B,z,zp,ta,tb,w,W,p,c,u,range){
  const iB=inv(B),v=sub(mul(mul(A,sub(B,aff1)),ta),sq(sub(ta,z))),ss=plus(sub(aff1,Z),mul(iB,sum(mul(sub(B,aff1),zp),tb,z)));
  c0=plus(c0,plus(sc(qf(-4,W),sq(ss)),sc(w,sub(sc(Q(2),v),sc(Q(4),sq(mul(v,ip)))))));
  const pd=sum(sc(Q(-3),c),sc(qf(-3,de),sub(A,C(2))),sc(qd(vp,w),A),u,con(p)),cd=sc(qp(qf(3,l),p),inv(z));
  const px=sum(sc(qf(8,W),mul(ss,iB)),sc(qf(2,w),A),sc(qf(-8,w),mul(mul(v,ip),iB)),sc(qf(-6,de),mul(zp,iB)),neg(u)),cx=sc(Q(4),sq(iB));return [pd,cd,px,cx,range];
 }
 const a=side(A,B,ZA,ZB,TA,TB,w,ww,pA,cb,uA,HA),b=side(B,A,ZB,ZA,TB,TA,ww,w,pB,ca,uB,HB);
 function group(s,k){const [d,c,p,v,h]=s,pd=axis(d,k)+d[6],cd=axis(c,k)-c[6],px=axis(p,k),cx=axis(v,k)-v[6];return max(stripInt(pd,cd,px-p[6],cx,...h),stripInt(pd,cd,px+p[6],cx,...h));}
 let high=null;for(let k=0;k<32;k++){const x=group(a,k),y=group(b,k),h=axis(c0,k)+c0[6],u=[x[0]*y[1]+y[0]*x[1]+h*x[1]*y[1],x[1]*y[1]];if(u[0]>=0n)return Q(1);high=high===null?u:max(high,u);}
 return Q(high[0],high[1]*SCALE);
}
function suggest(q,tight,N=0,M=0,kind='all'){let [[a,A],[b,B],[z,Z],[r,R],[t,T]]=q;B=Math.min(B,A);if(b>A+1e-12)return [-1,-1];a=Math.min(A,Math.max(a,b));b=Math.min(B,b);
const Lo=Math.max(0,(a-1)*(b-1)-1+z),Hi=(A-1)*(B-1)-1+Z;if(Hi< -1e-12)return [-1,-1];
const zal=z*r,zah=Z*R,zbl=z*(1-R),zbh=Z*(1-r);
const alow=zal/A,ahi=Math.max(0,Math.min(1,2-2/(3*R))),blow=zbl/B,bhi=Math.max(0,Math.min(1,2-2/(3*(1-r))));if(alow>ahi+1e-12||blow>bhi+1e-12)return [-1,-1];
const ttwo=Lo**2*Math.min(t*(1-t),T*(1-T)),zprod=Z*Z*Math.max(r*(1-r),R*(1-R),r<=.5&&R>=.5?.25:0);
let ml=N?N/(N-1):1, ms=M?M/(M-1):1;
if(kind==="mark"){const h=ahi>0?zal/ahi:0,rhoA=1/N+N/(3*(N-3))*Math.max(0,h/A-3/N)**2,
 rhoB=Math.max(1/M,1/7+(7/24)*Math.max(0,12/7-(3-zal)/b)**2);
 if(rhoA>=1||rhoB>=1)return [-1,-1];ml=1/(1-rhoA);ms=1/(1-rhoB);}
const y=9/20,cl=2-8*y/(a*b),cu=2-8*y/(A*B);if(cl<0)throw Error('invalid tangent');const zeroSq=(x,y)=>x>0?x*x:y<0?y*y:0;
function row(a,A,b,B,za,ZA,zb,ZB,ta,TA,dbHi,m){const l0lo=1-Z+((a-1)*za+ta+zb)/A,l0hi=1-z+((A-1)*ZA+TA+ZB)/a,ll=1-Z+((a-1)*za+ta+zb*(1-dbHi))/A;
return {base:cu*A*(B-1)*TA+4*y*y-4*m*l0lo*l0lo-cl*zeroSq(ta-ZA,TA-za),own:cu*A,other:8*m*l0hi/a,curve:4*m*zb/(A*A),win:cl*a,wop:8*m*ll/A};}
const X=row(a,A,b,B,zal,zah,zbl,zbh,Lo*t,Hi*T,bhi,ml),Y=row(b,B,a,A,zbl,zbh,zal,zah,Lo*(1-T),Hi*(1-t),ahi,ms);
function score(p,q,zl,zh,dl,dh){const d=q===0?(p>=0?dh:dl):Math.max(dl,Math.min(dh,p/(2*q))),x=d*(p-q*d);return (x<0?zl:zh)*x;}
function lowerTriple(a,A,b,B,c,C){const p=Math.min(a*b,a*B,A*b,A*B),P=Math.max(a*b,a*B,A*b,A*B);return Math.min(p*c,p*C,P*c,P*C);}
 const covA=lowerTriple(1-2/a,1-2/A,zal,zah,Lo*t-zah,Hi*T-zal),covB=lowerTriple(1-2/b,1-2/B,zbl,zbh,Lo*(1-T)-zbh,Hi*(1-t)-zbl);
 const cp=1-1/a-1/b,covCross=cp*(cp<0?zprod:z*z*Math.min(r*(1-r),R*(1-R)));
 let best=Infinity,choice=[-1,-1];
 for(const w of [.25,.375,.5,.625,.75]){
  const mixA=w*X.win+(1-w)*Y.wop,mixB=w*X.wop+(1-w)*Y.win;
  for(const [lambda,delta] of [[1,.5],[.75,.5],[1,.375]]){
   const wA=mixA-6*delta*zbh/b,wB=mixB-6*delta*zah/a;if(wA<=0||wB<=0)continue;
   const eta=Math.min(wA/(A-1),wB/(B-1));const z1=4*(1-w)*ms/(B*B*(A-1)**2),z2=4*w*ml/(A*A*(B-1)**2),z3=eta/(2*((A-1)*(B-1))**2);
   const penalty=ttwo*ttwo*Math.max(4/((A*(B-1))**2/(w*ml)+(B*(A-1))**2/((1-w)*ms)),Math.min(z1,z2,z3));const center=w*X.base+(1-w)*Y.base-eta*ttwo-penalty;
   const l=1-lambda,ca=lambda+l*(B-1),cb=lambda+l*(A-1),cla=lambda+l*(b-1),clb=lambda+l*(a-1);
   const c=Z*(ca*(4-6*R)+cb*(6*R-2))+6*l*zprod;
   const av=6*(lambda-delta),pay=(C,R)=>C>=av*R?0:2*C>=av*R?(av*R-C)/(R*R):av*av/(4*C);const pa=pay(wB,(tight?Math.min(5/6,3/8+4*zbh/3):1))*(A-1),pb=pay(wA,(tight?Math.min(5/6,3/8+4*zah/3):1))*(B-1);
   const P=w*X.own+(1-w)*Y.other+pa-3*clb-3*delta*(a-2+2*zbl/B)+9*delta*delta*A/(8*w);
   const Q=w*X.other+(1-w)*Y.own+pb-3*cla-3*delta*(b-2+2*zal/A)+9*delta*delta*B/(8*(1-w));
   const C=pa+(1-w)*Y.curve+3*l,V=pb+w*X.curve+3*l;
   const ov=-3*delta*(covA+covB+2*covCross)-9*delta*delta/8*(zal*zal/w+zbl*zbl/(1-w));
   const v=center+c+score(P,C,zal,zah,alow,ahi)+score(Q,V,zbl,zbh,blow,bhi)+ov;if(v<best){best=v;choice=[w*8,delta===.375?2:lambda===.75?1:0];}
  }
 }return choice;}


function oldExact(q){const domain={tight:true};
 function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<=0n)throw new Error("A rational denominator was not positive");
  let a=n<0n?-n:n,b=d;while(b){const t=a%b;a=b;b=t;}return [n/a,d/a];}
 const add=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],
  sub=(a,b)=>add(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),
  cmp=(a,b)=>a[0]*b[1]<b[0]*a[1]?-1:a[0]*b[1]>b[0]*a[1]?1:0,
  min=(...x)=>x.reduce((a,b)=>cmp(a,b)<0?a:b),max=(...x)=>x.reduce((a,b)=>cmp(a,b)>0?a:b);
 const zero=rat(0),one=rat(1),half=rat(1,2),third=rat(1,3),two=rat(2),three=rat(3),six=rat(6);


const sq=x=>mul(x,x),scale=(n,x)=>mul(rat(n),x),four=rat(4),eight=rat(8),nine=rat(9),oneMinus=x=>sub(one,x);
const mix=(a,b,w)=>add(mul(a,w),mul(b,oneMinus(w))),mid=(a,b)=>div(add(a,b),two),pos=x=>max(zero,x),
 gapSq=(a,b)=>cmp(a,zero)>0?sq(a):cmp(b,zero)<0?sq(b):zero;
function bound(q,opt){const [[aa,A],[b,bh],[z,Z],[r,R],[t,T]]=q,B=min(bh,A),a=max(aa,b);
 if(cmp(b,A)>0)return null;
 const av=sub(a,one),AV=sub(A,one),bv=sub(b,one),BV=sub(B,one);
 const lo=pos(add(sub(mul(av,bv),one),z)),hi=add(sub(mul(AV,BV),one),Z);
 if(cmp(hi,zero)<0)return null;
 const za=mul(z,r),ZA=mul(Z,R),zb=mul(z,oneMinus(R)),ZB=mul(Z,oneMinus(r));
 const cap=x=>pos(min(one,sub(two,div(two,scale(3,x)))));
 const da=div(za,A),DA=cap(R),db=div(zb,B),DB=cap(oneMinus(r));
 if(cmp(da,DA)>0||cmp(db,DB)>0)return null;
 const intersectHalf=cmp(r,half)<=0&&cmp(R,half)>=0,rz=max(mul(r,oneMinus(r)),mul(R,oneMinus(R)),intersectHalf?rat(1,4):zero);
 const zz=mul(sq(Z),rz),cross=mul(sq(lo),min(mul(t,oneMinus(t)),mul(T,oneMinus(T))));

 const ml=one,ms=one,cl=sub(two,div(rat(18,5),mul(a,b))),cu=sub(two,div(rat(18,5),mul(A,B)));if(cmp(cl,zero)<=0)throw Error('nonpositive variance coefficient');
 function row(a,A,AV,BV,za,ZA,zb,ZB,ta,TA,dbHi,m){
 const av=sub(a,one),base=add(mul(av,za),ta),l0lo=add(oneMinus(Z),div(add(base,zb),A)),l0hi=add(oneMinus(z),div(add(add(mul(AV,ZA),TA),ZB),a));
 const ll=add(oneMinus(Z),div(add(base,mul(zb,oneMinus(dbHi))),A));
 return {base:sub(add(mul(cu,mul(A,mul(BV,TA))),rat(81,100)),add(scale(4,mul(m,sq(l0lo))),mul(cl,gapSq(sub(ta,ZA),sub(TA,za))))),
  own:mul(cu,A),other:div(scale(8,mul(m,l0hi)),a),curve:div(scale(4,mul(m,zb)),sq(A)),win:mul(cl,a),wop:div(scale(8,mul(m,ll)),A)};
 }
 const X=row(a,A,AV,BV,za,ZA,zb,ZB,mul(lo,t),mul(hi,T),DB,ml),Y=row(b,B,BV,AV,zb,ZB,za,ZA,mul(lo,oneMinus(T)),mul(hi,oneMinus(t)),DA,ms);
 function score(p,q,zl,zh,dl,dh){const d=cmp(q,zero)===0?(cmp(p,zero)>=0?dh:dl):max(dl,min(dh,div(p,scale(2,q))));const v=mul(d,sub(p,mul(q,d)));return mul(cmp(v,zero)<0?zl:zh,v);}
 function lowerTriple(a,A,b,B,c,C){const p=min(mul(a,b),mul(a,B),mul(A,b),mul(A,B)),P=max(mul(a,b),mul(a,B),mul(A,b),mul(A,B));return min(mul(p,c),mul(p,C),mul(P,c),mul(P,C));}
 const covA=lowerTriple(oneMinus(div(two,a)),oneMinus(div(two,A)),za,ZA,sub(mul(lo,t),ZA),sub(mul(hi,T),za));
 const covB=lowerTriple(oneMinus(div(two,b)),oneMinus(div(two,B)),zb,ZB,sub(mul(lo,oneMinus(T)),ZB),sub(mul(hi,oneMinus(t)),zb));
 const cp=sub(sub(one,div(one,a)),div(one,b)),cCross=mul(cp,cmp(cp,zero)<0?zz:mul(sq(z),min(mul(r,oneMinus(r)),mul(R,oneMinus(R)))));
 function price(i,j){const w=rat(i,8),W=oneMinus(w),lambda=j===1?rat(3,4):one,delta=j===2?rat(3,8):half,l=oneMinus(lambda);
  const sixD=scale(6,delta),ca=sub(mix(X.win,Y.wop,w),div(mul(sixD,ZB),b)),cb=sub(mix(X.wop,Y.win,w),div(mul(sixD,ZA),a));
  if(cmp(ca,zero)<=0||cmp(cb,zero)<=0)return one;
  const eta=min(div(ca,AV),div(cb,BV)),x=sq(mul(A,BV)),y=sq(mul(B,AV));
  const sigma=div(four,add(div(x,w),div(y,W))),k=min(div(scale(4,W),y),div(scale(4,w),x),div(eta,scale(2,sq(mul(AV,BV)))));
  const pen=mul(sq(cross),max(sigma,k));
  const cA=add(lambda,mul(l,BV)),cB=add(lambda,mul(l,AV)),clA=add(lambda,mul(l,bv)),clB=add(lambda,mul(l,av));
  const c=add(mul(Z,add(mul(cA,sub(four,scale(6,R))),mul(cB,sub(scale(6,R),two)))),scale(6,mul(l,zz)));
  const avar=scale(6,sub(lambda,delta));function pay(cost,zopp){const r=domain.tight===true?min(rat(5,6),add(rat(3,8),mul(rat(4,3),zopp))):one,ar=mul(avar,r);return cmp(cost,ar)>=0?zero:cmp(scale(2,cost),ar)>=0?div(sub(ar,cost),sq(r)):div(sq(avar),scale(4,cost));}const pa=mul(AV,pay(cb,ZB)),pb=mul(BV,pay(ca,ZA));
  const vp=mul(rat(9,8),sq(delta)),sd=scale(3,delta);
  const pA=add(sub(sub(add(mix(X.own,Y.other,w),pa),scale(3,clB)),mul(sd,add(sub(a,two),div(scale(2,zb),B)))),div(mul(vp,A),w));
  const pB=add(sub(sub(add(mix(X.other,Y.own,w),pb),scale(3,clA)),mul(sd,add(sub(b,two),div(scale(2,za),A)))),div(mul(vp,B),W));
  const left=score(pA,add(add(pa,mul(W,Y.curve)),scale(3,l)),za,ZA,da,DA),right=score(pB,add(add(pb,mul(w,X.curve)),scale(3,l)),zb,ZB,db,DB);
  const ox=add(mul(sd,add(covA,add(covB,scale(2,cCross)))),mul(vp,add(div(sq(za),w),div(sq(zb),W))));
  return sub(add(sub(sub(mix(X.base,Y.base,w),mul(eta,cross)),pen),add(c,add(left,right))),ox);}
 if(opt[0]>=2&&opt[0]<=6&&opt[1]>=0&&opt[1]<=2){const v=price(...opt);if(cmp(v,zero)<0)return v;}
 for(let i=2;i<=6;i++)for(let j=0;j<3;j++){const v=price(i,j);if(cmp(v,zero)<0)return v;}throw Error("leaf failed all fifteen projected prices");
}

return bound(q,suggest(q.map(p=>p.map(x=>Number(x[0])/Number(x[1]))),true));
}

function choose(box){const r=(box[3][0]+box[3][1])/2,t=(box[4][0]+box[4][1])/2;
 const pos=(r,t)=>[Math.max(0,Math.min(18,Math.round((r-1/3)*54))),Math.max(0,Math.min(18,Math.round(t*18)))];
 const [i,j]=pos(r,t),[k,l]=pos(1-r,1-t),A=(box[0][0]+box[0][1])/2,B=(box[1][0]+box[1][1])/2;
 let out=[];for(const [a,b,swap] of [[i,j,0],[k,l,1],[i,j+1,0],[i,j-1,0],[i+1,j,0],[i-1,j,0]]){const raw=tab[Math.max(0,Math.min(18,a))*19+Math.max(0,Math.min(18,b))],p=swap?[1-raw[0],raw[1],raw[2],raw[4],raw[3]]:raw;out.push(p);}
 out.push([.5,1,.3,3.375,3.375],[.2,.8,.3,3.5,2.75],[.8,.8,.3,2.75,3.5],[.35,1,.3,3.25,3.25],[.65,1,.3,3.25,3.25]);return out;}

function run(slab){const [al,au,bl,bu]=slab.bounds.map(v=>Q(...v));const box=[[al,au],[bl,bu],[z0,Q(1,2)],[Q(1,3),Q(2,3)],[z0,o1]];let cursor=0,nodes=0,leaves=0,empty=0,oldPass=0,affinePass=0,depth=0,gap=null;
 function visit(q,d){const c=slab.path[cursor++];nodes++;depth=Math.max(depth,d);if(c==="."||(c>="A"&&c<="K")){leaves++;let v;if(c==="."){v=oldExact(q);if(v!==null)oldPass++;}else{const opts=choose(q.map(p=>p.map(num))),i=c.charCodeAt(0)-65;for(const j of [i,...opts.map((_,k)=>k).filter(k=>k!==i)]){v=affineBound(q,opts[j]);if(v===null||lt(v,z0))break;}if(v!==null)affinePass++;}
 if(v===null){empty++;return;}if(!lt(v,z0))throw Error("unverified leaf "+cursor+" on "+JSON.stringify(q.map(p=>p.map(num))));const a=qn(v);gap=gap===null?a:min(gap,a);return;}
 if(!["0","1","2","3","4"].includes(c))throw Error("invalid or truncated tree");const k=Number(c),m=mid(...q[k]),a=q.slice(),b=q.slice();a[k]=[q[k][0],m];b[k]=[m,q[k][1]];visit(a,d+1);visit(b,d+1);}
 visit(box,0);if(cursor!==slab.path.length||2*leaves!==nodes+1||leaves!==empty+oldPass+affinePass||gap===null)throw Error("incomplete tree");return {bounds:slab.bounds,nodes,leaves,empty,oldPass,affinePass,depth,minimumVerifiedGap:gap.map(String)};}
const rows=JSON.parse(readFileSync(new URL("unrestricted_eight_thirds_trees.json",import.meta.url),"utf8")), expected=[[[13,5],[8,3],[13,10],[12,5]],[[13,5],[8,3],[12,5],[51,20]],[[13,5],[8,3],[51,20],[13,5]],[[13,5],[79,30],[13,5],[79,30]],[[79,30],[8,3],[13,5],[79,30]],[[79,30],[8,3],[79,30],[8,3]]];if(JSON.stringify(rows.map(r=>r.bounds))!==JSON.stringify(expected))throw Error("wrong slab domain");console.log(JSON.stringify(rows.map(run),null,2));
