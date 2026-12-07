import {readFileSync} from "node:fs";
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

function unpack(obj){const {unique,root,path}=obj,a='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';let bytes=[],buf=0,nb=0;for(const ch of path.replace(/=+$/,'')){let v=a.indexOf(ch);if(v<0)throw Error('invalid alphabet');buf=(buf<<6)|v;nb+=6;if(nb>=8){nb-=8;bytes.push((buf>>>nb)&255);}}let c=0;function number(){let shift=0,s=0;while(1){if(c>=bytes.length||shift>49)throw Error("invalid varint");let b=bytes[c++];s+=(b&127)*2**shift;if(b<128)return s;shift+=7;}}let nodes=[[-1,0,0]];for(let i=1;i<=unique;i++){let x=number(),r=number(),l=Math.floor(x/5);if(l>=i||r>=i)throw Error("dictionary forward reference");nodes.push([x%5,l,r]);}if(number()!==root||c!==bytes.length||root<1||root>unique)throw Error('invalid compressed tree root');let text=[];function walk(i){if(!i){text.push('.');return;}const [a,l,r]=nodes[i];text.push(String(a));walk(l);walk(r);}walk(root);return text.join('')}


function replay(domain,code){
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
const box=[[rat(...domain.al),rat(...domain.au)],[rat(...domain.bl),rat(...domain.bu)],[zero,half],[third,rat(2,3)],[zero,one]];
let k=0,leaves=0,empty=0,gap=null,depth=0;const number=x=>Number(x[0])/Number(x[1]);
function visit(q,d){const v=code[k++];depth=Math.max(depth,d);if(v==="."){leaves++;const opt=suggest(q.map(p=>p.map(number)),domain.tight===true);const a=bound(q,opt);if(a===null){empty++;return;}if(cmp(a,zero)>=0)throw Error("unverified bound");gap=gap===null?neg(a):min(gap,neg(a));return;}
 if(!["0","1","2","3","4"].includes(v))throw Error("truncated or invalid split");const i=Number(v),m=mid(...q[i]),left=q.slice(),right=q.slice();left[i]=[q[i][0],m];right[i]=[m,q[i][1]];visit(left,d+1);visit(right,d+1);}
visit(box,0);if(k!==code.length||2*leaves-1!==k||gap===null)throw Error("incomplete replay");return {bounds:[domain.al,domain.au,domain.bl,domain.bu],nodes:k,leaves,empty,depth,minimumVerifiedGap:gap.map(String)};}
const ts=[0,4,8,11].flatMap(i=>JSON.parse(readFileSync(new URL("unrestricted_thirteen_fifths_part_"+i+".json",import.meta.url),"utf8")));
if(ts.some((b,i)=>b.index!==i||b.tight!==[3,12,13].includes(i)))throw Error("unexpected price mode or index");
const expected=[[[5,2],[13,5],[21,16],[11,5]],[[5,2],[13,5],[11,5],[12,5]],[[5,2],[13,5],[12,5],[49,20]],[[5,2],[13,5],[49,20],[5,2]],[[5,2],[101,40],[5,2],[101,40]],[[101,40],[51,20],[5,2],[101,40]],[[101,40],[51,20],[101,40],[51,20]],[[51,20],[103,40],[5,2],[101,40]],[[51,20],[103,40],[101,40],[51,20]],[[51,20],[103,40],[51,20],[103,40]],[[103,40],[13,5],[5,2],[101,40]],[[103,40],[13,5],[101,40],[51,20]],[[103,40],[13,5],[51,20],[103,40]],[[103,40],[13,5],[103,40],[13,5]]];
if(ts.length!==expected.length||ts.some((b,i)=>JSON.stringify([b.al,b.au,b.bl,b.bu])!==JSON.stringify(expected[i])))throw Error("unexpected slab bounds");
console.log(JSON.stringify(ts.map(b=>replay(b,unpack(b.dictionary))),null,2));
