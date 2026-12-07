const L=1n<<64n;
const abs=n=>n<0n?-n:n;
const ceil=(n,d)=>{if(d<=0n)throw Error("bad denominator");return n>=0n?(n+d-1n)/d:n/d;};
const floor=(n,d)=>-ceil(-n,d);
function rat(n,d=1n){n=BigInt(n);d=BigInt(d);if(!d)throw Error("zero divisor");if(d<0n){n=-n;d=-d;}let g=abs(n),h=d;while(h){const t=g%h;g=h;h=t;}return [n/g,d/g];}
const a=(x,y)=>rat(x[0]*y[1]+y[0]*x[1],x[1]*y[1]),s=(x,y)=>rat(x[0]*y[1]-y[0]*x[1],x[1]*y[1]),
 m=(x,y)=>rat(x[0]*y[0],x[1]*y[1]),v=(x,y)=>rat(x[0]*y[1],x[1]*y[0]),neg=x=>[-x[0],x[1]],sqR=x=>m(x,x),cubeR=x=>m(x,sqR(x)),cmp=(x,y)=>x[0]*y[1]-y[0]*x[1],min=(x,y)=>cmp(x,y)<=0n?x:y,max=(x,y)=>cmp(x,y)>=0n?x:y;
const n=i=>rat(i),z=n(0),o=n(1),two=n(2),three=n(3),up=x=>ceil(x[0]*L,x[1]),down=x=>floor(x[0]*L,x[1]),mulI=(i,x)=>m(n(i),x);
function affConst(x){const n=x[0]*L,d=x[1];return [n/d,0n,0n,0n,0n,0n,n%d?1n:0n];}
const norm=(x)=>abs(x[1])+abs(x[2])+abs(x[3])+abs(x[4])+abs(x[5])+x[6];
const affAdd=(a,b)=>a.map((x,i)=>x+b[i]);
const affNeg=a=>a.map((x,i)=>i===6?x:-x),affSub=(a,b)=>affAdd(a,affNeg(b)),sumA=(...xs)=>xs.reduce(affAdd);
function affScale(q,a){const [n,d]=q;let err=ceil(abs(n)*a[6],d);const val=a.slice(0,6).map(x=>{const u=x*n;if(u%d)err++;return u/d;});return [...val,err];}
function affMul(a,b){let err=ceil(abs(a[0])*b[6]+abs(b[0])*a[6]+norm(a)*norm(b),L);const val=a.slice(0,6).map((x,i)=>{const u=i===0?x*b[0]:x*b[0]+b[i]*a[0];if(u%L)err++;return u/L;});return [...val,err];}
function affInv(a){const q=a[0],t=norm(a);if(q<=t)throw "singular affine reciprocal";const L2=L*L,q2=q*q;let err=ceil(L2*a[6],q2)+ceil(L2*t*t,q2*(q-t));const result=a.slice(0,6).map((b,i)=>{const n=i?-L2*b:L2,d=i?q2:q;if(n%d)err++;return n/d;});return [...result,err];}
const affDiv=(a,b)=>affMul(a,affInv(b)),square=a=>affMul(a,a),sc=(k,a)=>affScale(n(k),a);
function coord(pair,i){const c=affConst(m(rat(1,2),a(...pair))),d=affConst(m(rat(1,2),s(pair[1],pair[0])));c[i+1]=d[0];c[6]+=d[6];return c;}
function boundVars(al,au,bl,bu,zlo,zhi,rhi,tlo,thi,big=false){const dl=v(sqR(zlo),big?rat(3,2):au),dh=m(zhi,max(z,min(o,s(two,v(two,m(three,rhi)))))),om=big?z:v(s(bl,o),n(100));if(cmp(dl,dh)>0n||dh[0]<=0n)return null;
const usable=s(au,v(sqR(zlo),dh)),mex=big?usable:min(o,usable);if(mex[0]<=0n)return null;const cap=min(s(m(s(bu,o),thi),v(sqR(tlo),mex)),m(rat(1,4),m(au,sqR(s(bu,o)))));return cmp(cap,om)<0n?null:[down(dl),up(dh),down(om),up(cap)];}
function rectangle(p,q,c,e,b,lo,hi,wl,wu){const L2=L*L;let best=null;
const at=(d,k,w,j)=>{const kk=k*k,jj=j*j,D=kk*jj*L2;
const N=L*(p*d*k*jj+q*w*j*kk)-c*d*d*jj-e*w*w*kk+b*d*w*k*j;const u=ceil(N,D);if(best===null||u>best)best=u;};
for(const d of [lo,hi]){at(d,1n,wl,1n);at(d,1n,wu,1n);if(e>0n){const j=2n*e,w=q*L+b*d;if(w>wl*j&&w<wu*j)at(d,1n,w,j);}}
if(c>0n)for(const w of [wl,wu]){const k=2n*c,d=p*L+b*w;if(d>lo*k&&d<hi*k)at(d,k,w,1n);}
const k=4n*c*e-b*b;if(c>0n&&k>0n){const d=L*(2n*e*p+b*q),w=L*(2n*c*q+b*p);if(d>=lo*k&&d<=hi*k&&w>=wl*k&&w<=wu*k)at(d,k,w,k);}return best;}
function exactUpper(box,prices,marked=false){
 if(prices.length!==(marked?13:12)||prices.some(x=>!Number.isSafeInteger(x)))throw Error("invalid price row");
 const [w,la,de,ua,ub,ka,kb,sa,sb,xi,nu0,zz,rho=z]=prices.map(k=>rat(k,100)),ww=s(o,w),l=s(o,la);
 if(w[0]<=0n||ww[0]<=0n||la[0]<0n||l[0]<0n||de[0]<0n||cmp(de,la)>0n||cmp(a(de,xi),la)>0n||ua[0]<=0n||ub[0]<=0n||[ka,kb,sa,sb,nu0,zz,rho].some(x=>x[0]<0n))throw Error("invalid dual");
 let [[al,au],[bl,bu],[zl,zu],[rl,ru],[tl,tu]]=box;bu=min(bu,au);al=max(al,bl);if(cmp(al,au)>0n||cmp(bl,bu)>0n)return null;
 const lowT=a(s(m(s(al,o),s(bl,o)),o),zl),highT=a(s(m(s(au,o),s(bu,o)),o),zu);
 const tlA=max(marked?z:rat(1,100),m(lowT,tl)),thA=m(highT,tu),tlB=max(rat(1,100),m(lowT,s(o,tu))),thB=m(highT,s(o,tl));
 if(cmp(thA,marked?z:rat(1,100))<0n||cmp(thB,rat(1,100))<0n)return null;
 const zaL=m(zl,rl),zaU=m(zu,ru),zbL=m(zl,s(o,ru)),zbU=m(zu,s(o,rl));
 const HA=boundVars(al,au,bl,bu,zaL,zaU,ru,tlA,thA,marked),HB=boundVars(bl,bu,al,au,zbL,zbU,s(o,rl),tlB,thB);if(!HA||!HB)return null;
 const eta=min(v(ua,s(au,o)),v(ub,s(bu,o))),price=mulI(6,s(s(la,de),xi));
 const R_A=min(rat(5,6),a(rat(3,8),m(rat(4,3),zbU))),R_B=min(rat(5,6),a(rat(3,8),m(rat(4,3),zaU)));
 function pay(u,R){const q=m(price,R);return cmp(u,q)>=0n?z:cmp(mulI(2,u),q)>=0n?v(s(q,u),sqR(R)):v(sqR(price),mulI(4,u));}
 const pA=m(s(au,o),pay(ub,min(R_A,max(z,s(o,v(tlB,s(au,o))))))),pB=m(s(bu,o),pay(ua,R_B)),zpa=min(m(rat(1,16),m(ka,sqR(al))),zz),zpb=min(m(rat(1,16),m(kb,sqR(bl))),zz),nu=a(nu0,mulI(3,max(zpa,zpb)));
 const C=affConst,S=affScale,M=affMul,I=affInv,div=affDiv,sub=affSub,plus=sumA,one=C(o);
 const [A,B,Z,r,t]=[[al,au],[bl,bu],[zl,zu],[rl,ru],[tl,tu]].map(coord),P=M(A,B),ip=I(P),a1=sub(A,one),b1=sub(B,one);
 const T=plus(M(a1,b1),C(n(-1)),Z),TA=M(T,t),TB=M(T,sub(one,t)),ZA=M(Z,r),ZB=M(Z,sub(one,r));
 const ca=plus(C(la),S(l,b1)),cb=plus(C(la),S(l,a1)),uA=sub(C(ua),S(m(rat(1,100),eta),I(b1))),uB=marked?C(ub):sub(C(ub),S(m(rat(1,100),eta),I(a1)));
 const zprod=M(ZA,ZB),g0=plus(M(sub(one,sc(2,I(A))),M(ZA,sub(TA,ZA))),M(sub(one,sc(2,I(B))),M(ZB,sub(TB,ZB))),sc(2,M(sub(sub(one,I(A)),I(B)),zprod)));
 const ge0=plus(sc(2,M(TA,TB)),M(M(sub(A,C(two)),TA),sub(div(sub(TA,ZA),A),b1)),M(M(sub(B,C(two)),TB),sub(div(sub(TB,ZB),B),a1)),sc(-2,div(M(TA,ZB),A)),sc(-2,div(M(TB,ZA),B)));
 const ma0=sub(sc(4,ZB),sc(2,ZA)),mb0=sub(sc(4,ZA),sc(2,ZB));
 let c0=plus(M(ca,ma0),M(cb,mb0),S(mulI(6,l),zprod),S(mulI(-3,de),g0),S(m(rat(-9,8),sqR(de)),plus(S(v(o,w),square(ZA)),S(v(o,ww),square(ZB)))),S(neg(eta),marked?M(TA,TB):sub(M(TA,TB),C(rat(1,10000)))),S(mulI(-3,xi),ge0),S(mulI(2,nu),zprod),S(neg(zpa),mb0),S(neg(zpb),ma0));
 if(marked){const ctrace=M(ip,M(plus(A,TA,sc(-1,ZA)),plus(B,TB,sc(-1,ZB))));c0=plus(c0,S(mulI(-8,rho),ctrace),C(mulI(24,sqR(rho))));}
 function side(A,B,zA,zB,ta,tb,w,p,c,u,h,R,ks,ko,sv,so,zown){
  const iB=I(B),H=sub(B,one),iH=I(H),a3=M(A,square(A)),a2=sub(A,C(two)),w0=s(o,w);
  const deg=sub(M(M(A,H),ta),square(sub(ta,zA))),s0=plus(sub(one,Z),M(iB,plus(M(H,zB),tb,zA)));
  const crit=plus(M(B,sub(A,one)),sc(-1,tb),sc(-1,M(a2,zB)),sc(-1,M(A,plus(ta,zA))),M(square(ta),iH),S(v(n(4),R),square(zA)),S(rat(-1,4),sub(sc(4,zB),sc(2,zA))));
  c0=plus(c0,S(mulI(8,rho),M(deg,ip)),S(ks,plus(S(rat(1,16),M(a3,sub(sc(4,zA),sc(2,zB)))),C(sqR(sv)),S(neg(sv),crit))),
    S(v(rat(9,8),w),sub(S(sqR(xi),sub(M(M(A,H),ta),square(ta))),S(mulI(2,m(de,xi)),M(zA,ta)))),
    S(mulI(-4,w0),square(s0)),S(w,sub(sc(2,deg),sc(4,square(M(deg,ip))))));
  const exD=plus(C(s(mulI(3,zown),m(rat(3,4),m(ko,so)))),S(m(rat(-3,16),ks),a3),S(v(mulI(6,m(ks,sv)),sqR(R)),zA),S(mulI(-3,xi),a2),S(v(m(rat(-9,8),sqR(xi)),w),A));
  const exX=plus(C(m(ko,so)),S(mulI(3,xi),a2),S(mulI(-6,xi),M(tb,iB)),S(v(m(rat(9,8),sqR(xi)),w),A));
  const fw=S(mulI(3,m(ks,sv)),M(iH,square(iH)));
  const pd=plus(exD,sc(-3,c),S(mulI(-3,de),a2),S(v(m(rat(9,8),sqR(de)),w),A),u,C(p));
  const cd=plus(S(a(a(mulI(3,l),p),nu),I(zA)),C(v(mulI(3,m(ks,sv)),cubeR(R))));
  const px=plus(S(mulI(8,rho),M(A,ip)),exX,S(mulI(8,w0),M(s0,iB)),S(mulI(2,w),A),S(mulI(-8,w),M(M(deg,ip),iB)),S(mulI(-6,de),M(zB,iB)),sc(-1,u)),cx=sc(4,square(iB));
  return [plus(pd,px),sc(-1,px),plus(cd,cx),plus(cx,fw),sc(2,cx),h];
 }
 const ac=side(A,B,ZA,ZB,TA,TB,w,pA,cb,uA,HA,R_A,ka,kb,sa,sb,zpa),bc=side(B,A,ZB,ZA,TB,TA,ww,pB,ca,uB,HB,R_B,kb,ka,sb,sa,zpb);
 function corner(x,i){let a=x[0];for(let j=0;j<5;j++)a+=(i>>j)&1?x[j+1]:-x[j+1];return a;}
 function bound([p,q,c,e,b,lim],j){return rectangle(corner(p,j)+p[6],corner(q,j)+q[6],corner(c,j)-c[6],corner(e,j)-e[6],corner(b,j)+b[6],...lim);}
 let result=null;
 for(let i=0;i<32;i++){const t=corner(c0,i)+c0[6]+bound(ac,i)+bound(bc,i);if(result===null||t>result)result=t;}
 return result;
}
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

return bound(q,[-1,-1]);
}

function walk(ds,str,pr,marked,region=null){const [al,au,bl,bu]=ds.map(x=>rat(...x)),root=region?region.map(pair=>pair.map(x=>rat(...x))):[[al,au],[bl,bu],[z,rat(1,2)],[rat(1,3),rat(2,3)],[z,o]],res={nodes:0,leaves:0,depth:0,old:0,oldEmpty:0,strip:0,stripEmpty:0,largest:null};let at=0;
function go(q,d){res.nodes++;res.depth=Math.max(d,res.depth);const c=str[at++];if(!c)throw Error("truncated tree");if(c==="."){const val=oldExact(q);if(val===null)res.oldEmpty++;else if(val[0]>=0n)throw Error("failed old leaf");res.old++;res.leaves++;return;}
if(c>="0"&&c<="4"){const j=c.charCodeAt(0)-48,[x,y]=q[j],middle=m(rat(1,2),a(x,y)),l=q.slice(),r=q.slice();l[j]=[x,middle];r[j]=[middle,y];go(l,d+1);go(r,d+1);return;}
const k=c.charCodeAt(0)-65;if(k<0||k>=pr.length)throw Error("bad leaf");const h=exactUpper(q,pr[k],marked);if(h===null)res.stripEmpty++;else{if(h>=0n)throw Error("failed signed upper at "+at+" value "+h);if(res.largest===null||BigInt(res.largest)<h)res.largest=h.toString();}res.strip++;res.leaves++;}
go(root,0);if(at!==str.length||2*res.leaves!==res.nodes+1)throw Error("wrong tree size");return res;}
function verify(cert,domains,marked){if(JSON.stringify(cert.ranges)!==JSON.stringify(domains)||cert.forest.length!==domains.length)throw Error("wrong domains");return domains.map((q,i)=>walk(q,cert.forest[i],cert.prices,marked));}
function verifyRegions(data,regions){if(JSON.stringify(data.domains)!==JSON.stringify(regions)||data.forest.length!==regions.length)throw Error("wrong region domain");return regions.map((q,i)=>walk(q.slice(0,2).flat(),data.forest[i],data.prices,true,q));}
export {verify,verifyRegions};
