const abs=a=>a<0n?-a:a;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return abs(a)}
function rat(a,b=1n){if(!b)throw Error('zero denominator');const g=gcd(a,b)*(b<0n?-1n:1n);return {a:a/g,b:b/g}}
const add=(u,v)=>rat(u.a*v.b+u.b*v.a,u.b*v.b),sub=(u,v)=>rat(u.a*v.b-u.b*v.a,u.b*v.b),mul=(u,v)=>rat(u.a*v.a,u.b*v.b),div=(u,v)=>rat(u.a*v.b,u.b*v.a);
const zero=rat(0n),one=rat(1n),coeff=(p,j)=>p[j]??zero;
const psum=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>add(coeff(p,i),coeff(q,i)));
function pmul(p,q){const r=Array(p.length+q.length-1).fill(zero);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]=add(r[i+j],mul(p[i],q[j]));return r}
const at=(p,t)=>p.reduceRight((u,v)=>add(mul(u,t),v),zero),diff=p=>p.slice(1).map((v,i)=>mul(v,rat(BigInt(i+1))));
const fmt=z=>z.b===1n?String(z.a):z.a+'/'+z.b;
function isqrt(n){if(n<2n)return n;let z=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const t=(z+n/z)>>1n;if(t>=z)return z;z=t;}}
function sqrtRat(z){if(z.a<0n)return null;const a=isqrt(z.a),b=isqrt(z.b);return a*a===z.a&&b*b===z.b?rat(a,b):null;}

const neg=t=>rat(-t.a,t.b),scale=(p,s)=>p.map(t=>mul(t,s)),trim=p=>{const t=[...p];while(t.length&&!t.at(-1).a)t.pop();return t;};
function pdiv(a,b){let r=trim(a);if(!b.length)throw Error('division zero');const q=Array(Math.max(0,a.length-b.length+1)).fill(zero);while(r.length>=b.length){const k=r.length-b.length,c=div(r.at(-1),b.at(-1));q[k]=c;for(let i=0;i<b.length;i++)r[k+i]=sub(r[k+i],mul(c,b[i]));r=trim(r);}return [trim(q),r];}
function monic(p){return p.length?scale(p,div(one,p.at(-1))):[];}
function pgcd(a,b){const to=p=>{const v=trim(p);return v.length?primitive(v):[];};let x=to(a),y=to(b);while(y.length){while(x.length>=y.length){const i=x.length-y.length,u=x.at(-1),v=y.at(-1);for(let k=0;k<x.length;k++)x[k]=v*x[k]-(k>=i?u*y[k-i]:0n);while(x.length&&!x.at(-1))x.pop();if(x.length){const g=x.reduce(gcd,0n);x=x.map(j=>j/g);}}[x,y]=[y,x];}return monic(x.map(t=>rat(t)));}
function primitive(p){const d=p.reduce((a,z)=>a/gcd(a,z.b)*z.b,1n),v=p.map(z=>z.a*(d/z.b)),h=v.reduce(gcd,0n);return v.map(z=>z/h);}
const pr=(u,v)=>u.length&&v.length?pmul(u,v):[], minus=(u,v)=>trim(psum(u,scale(v,rat(-1n)))),frac=(n,d=[one])=>{n=trim(n);d=trim(d);if(!d.length)throw Error('zero divisor');if(!n.length)return {n:[],d:[one]};const g=pgcd(n,d);n=pdiv(n,g)[0];d=pdiv(d,g)[0];const u=div(one,d.at(-1));return {n:scale(n,u),d:scale(d,u)};},sumF=(a,b)=>frac(psum(pr(a.n,b.d),pr(b.n,a.d)),pr(a.d,b.d)),negF=a=>frac(scale(a.n,rat(-1n)),a.d),subF=(a,b)=>sumF(a,negF(b)),mulF=(a,b)=>frac(pr(a.n,b.n),pr(a.d,b.d)),divF=(a,b)=>frac(pr(a.n,b.d),pr(a.d,b.n)),constF=n=>frac([rat(BigInt(n))]),sqF=v=>mulF(v,v),zeroF=constF(0),oneF=constF(1);
function polynomialRoot(f){if(f.length%2!==1)return null;const h=(f.length-1)/2,r=Array(h+1).fill(zero);r[h]=sqrtRat(f.at(-1));if(!r[h])return null;for(let j=h-1;j>=0;j--){let v=f[j+h];for(let t=j+1;t<h;t++)v=sub(v,mul(r[t],r[h+j-t]));r[j]=div(v,mul(rat(2n),r[h]));}return trim(minus(pr(r,r),f)).length?null:r;}
function symbolicFiber(d){
 const Z=frac([zero,one]),b=frac(d.b.map(z=>rat(BigInt(z)))),c=frac(d.c.map(z=>rat(BigInt(z)))),abc=[oneF,b,c],W=mulF(b,c),E=sumF(sumF(b,c),W),S=sumF(sumF(b,c),oneF),a4=mulF(W,S);
 function mark(t){const x=frac(t.map(z=>rat(BigInt(z)))),D=abc.map(a=>sumF(mulF(a,x),oneF)).reduce(mulF),y=polynomialRoot(D.n);if(!y||D.d.length!==1||D.d[0].a!==1n)throw Error('mark root');const sg=at(y,rat(3n)).a<0n?rat(-1n):one;return [mulF(W,x),mulF(W,frac(scale(y,sg)))];}
 function plus(P,Q){if(!P)return Q;if(!Q)return P;const [x,y]=P,[z,t]=Q;let l;if(!subF(x,z).n.length){if(subF(y,t).n.length||!y.n.length)return null;l=divF(sumF(sumF(mulF(constF(3),sqF(x)),mulF(constF(2),mulF(E,x))),a4),mulF(constF(2),y));}else l=divF(subF(y,t),subF(x,z));const h=subF(subF(subF(sqF(l),E),x),z);return [h,subF(mulF(l,subF(x,h)),y)];}
 function tx(P,idx){if(!P)return null;const x=divF(P[0],W);if(idx<0)return x;const c=abc[idx],ab=divF(W,c),numer=subF(subF(mulF(constF(2),c),S),mulF(ab,x)),den=mulF(ab,sumF(oneF,mulF(c,x)));return divF(numer,den);}
 function half(P){const [x,y]=P,r=[];for(const a of abc){const F=sumF(x,divF(W,a)),u=polynomialRoot(F.n),v=polynomialRoot(F.d);if(!u||!v)throw Error('not a generic half');r.push(frac(u,v));}const out=[];for(const i of [1,-1])for(const j of [1,-1])for(const k of [1,-1]){const q=[mulF(constF(i),r[0]),mulF(constF(j),r[1]),mulF(constF(k),r[2])];if(sumF(q.reduce(mulF),y).n.length)continue;const h=sumF(sumF(mulF(q[0],q[1]),mulF(q[1],q[2])),mulF(q[0],q[2])),Q=[sumF(x,h),subF(negF(y),mulF(q.reduce(sumF),h))],R=plus(Q,Q);if(subF(R[0],x).n.length||subF(R[1],y).n.length)throw Error('generic half check');out.push(Q);}return out;}
 return {mark,plus,tx,half};}
function rationalChartPool(model,limit,generators,onlyOriginal=false){
 const A=BigInt(model.A),B=BigInt(model.k),C=BigInt(model.c),abc=[A,B,C],W=A*B*C,E=A*B+B*C+C*A,S=A+B+C,W2=W*W,e1=W*S;
 const abs=n=>n<0n?-n:n,gcd=(a,b)=>{while(b){const c=a%b;a=b;b=c;}return a;},root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const v=(x+n/x)>>1n;if(v>=x)return x;x=v;}};
 function norm(n,y,d){if(d<0n){d=-d;y=-y;}const g=gcd(abs(n),d*d),r=root(g);if(r*r!==g||d%r||y%(g*r))throw Error('projective denominator');return [n/g,y/(g*r),d/r];}
 function add(P,Q){if(!P)return Q;if(!Q)return P;const [p,y,d]=P,[q,t,s]=Q,dd=d*d,ss=s*s;let h=q*dd-p*ss,v=t*dd*d-y*ss*s,den,n,a,b;
 if(!h){if(v||!y)return null;h=2n*y;v=3n*p*p+2n*E*p*dd+e1*dd*dd;den=d*h;n=v*v-h*h*(2n*p+E*dd);a=h*h;b=a*h;}
 else{den=d*s*h;n=v*v-h*h*(p*ss+q*dd+E*dd*ss);a=ss*h*h;b=a*s*h;}
 return norm(n,v*(p*a-n)-y*b,den);}
const XP=new Map,rt=abc.map(a=>-W/a);function push(n,d){if(!d)return;if(d<0n){n=-n;d=-d;}const g=gcd(abs(n),d);n/=g;d/=g;XP.set(n+'/'+d,[n,d]);}
 function test(P){if(!P)return;const [N,V,D]=P,d=D*D;push(N,d);for(let i=0;i<3;i++){const e=rt[i],k=N-e*d,g=(e-rt[(i+1)%3])*(e-rt[(i+2)%3]);push(e*k+g*d,k);}}
 const G=generators.map(z=>z.map(BigInt));const pm=G.map(P=>{const a=[null];for(let j=1;j<=limit;j++)a.push(add(a.at(-1),P));return a;});const neg=P=>P?[P[0],-P[1],P[2]]:null,marks=new Set;let words=0;
 function rec(i,left,P,active){if(i===G.length){words++;test(P);return;}rec(i+1,left,P,active);for(let j=1;j<=left;j++){rec(i+1,left-j,add(P,pm[i][j]),true);if(active)rec(i+1,left-j,add(P,neg(pm[i][j])),true);}}
 rec(0,limit,null,false);const x=[...XP.values()];if(onlyOriginal){const marks=[];for(const [n,d] of x){const den=W*d;if(n%den||n/den<=0n)continue;const u=n/den,F=abc.reduce((m,a)=>m*(a*u+1n),1n),v=root(F);if(v*v!==F)throw Error('original ordinate');marks.push([String(u),String(v)]);}marks.sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1);return {points:x.length,possible:0,max:marks.length,good:[{abc:abc.map(String),marks,unchanged:true}]};}const groups=new Map;for(const point of x){const k=String(point[1]);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(point);}const buckets=[...groups].map(([d,pts])=>[BigInt(d),pts]).sort((a,b)=>a[0]<b[0]?-1:1),good=[],seed=abc.map(String).sort().join(',');let max=0,possible=0;
 for(const [d,origins] of buckets){const permitted=[];for(const [q,pts] of buckets){if(q>d)break;if(d%q===0n)permitted.push(...pts);}if(permitted.length<5)continue;
 for(const [u] of origins){const dif=rt.map(e=>u-e*d);if(dif.some(z=>z<=0n))continue;const L=dif.reduce((v,t)=>v/gcd(v,t)*t,1n),abc2=dif.map(z=>L/z).sort((a,b)=>a<b?-1:1);if(abc2[0]===abc2[1]||abc2[1]===abc2[2])throw Error('coefficient collision');const can=[];for(const [n,q] of permitted){const m=n*(d/q)-u;if(m>=L)can.push(m);}if(can.length<4)continue;possible++;const marks=can.filter(m=>m%L===0n).map(m=>m/L);max=Math.max(max,marks.length);if(marks.length>=4){const rows=marks.map(x=>{const F=abc2.reduce((m,a)=>m*(a*x+1n),1n),v=root(F);if(v*v!==F)throw Error('chart square');return [String(x),String(v)];});good.push({abc:abc2.map(String),marks:rows,origin:[String(u),String(d)],unchanged:abc2.map(String).sort().join(',')===seed});}}}
return {model:[model.A,model.k,model.c],limit,words,points:x.length,denominators:buckets.length,possible,max,good};}
function rationalPublishedCharts(d,maxP,maxQ,radius,startQ=2,endQ=maxQ,minP=1,onlyOriginal=false){
const g=symbolicFiber(d),P=g.mark([0]),A0=g.mark(d.marks[0]),B0=g.mark(d.marks[1]),H=g.half(g.plus(P,d.name==='Sadowski'?B0:A0))[d.name==='Sadowski'?3:0],G=[H,A0,B0];
const evalF=(f,t)=>div(at(f.n,t),at(f.d,t)),gensInt=(G,t,A)=>G.map(Q=>{const u=mul(evalF(Q[0],t),rat(A*A)),v=mul(evalF(Q[1],t),rat(A*A*A)),w=isqrt(u.b);if(w*w!==u.b||w*w*w%v.b)throw Error('denominator');return [u.a,v.a*(w**3n/v.b),w].map(String);});
let sources=0,points=0,possible=0,max=0,good=[],byQ={};
for(let q=startQ;q<=endQ;q++)for(let p=minP;p<=maxP;p++){const t=rat(BigInt(p),BigInt(q));if(t.b!==BigInt(q))continue;const A=BigInt(q)**BigInt(d.c.length-1),bb=mul(rat(A),at(d.b.map(z=>rat(BigInt(z))),t)),cc=mul(rat(A),at(d.c.map(z=>rat(BigInt(z))),t)),B=bb.a,C=cc.a;if(bb.b!==1n||cc.b!==1n||gcd(A,gcd(B,C))!==1n)throw Error('scaling');if(!B||!C||A===B||A===C||B===C)continue;
const o=rationalChartPool({A:String(A),k:String(B),c:String(C)},radius,gensInt(G,t,A),onlyOriginal);sources++;points+=o.points;possible+=o.possible;max=Math.max(max,o.max);byQ[q]=(byQ[q]||0)+1;for(const z of o.good)if(!z.unchanged||z.marks.length>4)good.push({p,q,...z});}return {name:d.name,maxP,maxQ,radius,sources,points,possible,max,good,byQ};}
function integralSpecializations(f,cap=2000000){
const [Q,R]=pdiv(f.n,f.d);if(!R.length)return {polynomial:Q.map(fmt)};const lcm=(x,y)=>x/gcd(x,y)*y,L=Q.reduce((t,z)=>lcm(t,z.b),1n),D=[...f.d,...R].reduce((t,z)=>lcm(t,z.b),1n),q=f.d.map(z=>z.a*(D/z.b)),r=R.map(z=>z.a*(D/z.b)),p=Q.map(z=>z.a*(L/z.b)),evalp=(a,k)=>a.reduceRight((z,t)=>z*k+t,0n);
 function shift(a,s){let b=[];for(let i=a.length-1;i>=0;i--){const v=Array(b.length+1).fill(0n);for(let j=0;j<b.length;j++){v[j]+=s*b[j];v[j+1]+=b[j];}v[0]+=a[i];b=v;}return b;}
 function valid(K){const aa=shift(q,BigInt(K)),ss=shift(r,BigInt(K));return ss[0]!==0n&&(ss.every(z=>z>=0n)||ss.every(z=>z<=0n))&&aa.every((z,i)=>z>=L*abs(ss[i]||0n))&&aa[0]>L*abs(ss[0]);}
 let K=3;while(!valid(K)&&K<=cap)K*=2;let upper=K<=cap?K:null;if(upper){let l=2,h=K;while(h-l>1){const m=Math.floor((l+h)/2);if(valid(m))h=m;else l=m;}upper=h;}const limit=upper??Math.min(cap,5000),hits=[];for(let k=3;k<limit;k++){const t=BigInt(k),v=evalp(q,t),w=evalp(r,t);if(!v||(L*w)%v)continue;const a=evalp(p,t)+(L*w)/v;if(a>0n&&a%L===0n)hits.push([k,String(a/L)]);}return {upper,limit,L:String(L),hits};}
function symbolicWords(d,R,start=0,end=100000){const g=symbolicFiber(d),P=g.mark([0]),A=g.mark(d.marks[0]),B=g.mark(d.marks[1]),hs=g.half(g.plus(P,d.name==='Sadowski'?B:A)),H=hs[d.name==='Sadowski'?3:0],G=[H,A,B],mult=G.map(z=>{let l=[null];for(let i=1;i<=R;i++)l.push(g.plus(l.at(-1),z));return l;});const out=[];let count=0;for(let a=-R;a<=R;a++)for(let b=-R;b<=R;b++)for(let c=-R;c<=R;c++){const v=[a,b,c];if(Math.abs(a)+Math.abs(b)+Math.abs(c)>R||!(v.find(z=>z)>0))continue;const ix=count++;if(ix<start||ix>=end)continue;let p=null;for(let j=0;j<3;j++)if(v[j]){const q=mult[j][Math.abs(v[j])];p=g.plus(p,v[j]<0?[q[0],negF(q[1])]:q);}if(!p)continue;for(let t=-1;t<3;t++){const x=g.tx(p,t);if(!x)continue;const r=integralSpecializations(x);out.push({v,t,deg:[x.n.length-1,x.d.length-1],...r});}}return {name:d.name,radius:R,count,out};}

import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
export {rat, add, sub, mul, div, zero, one, fmt, sqrtRat, pdiv, minus, symbolicFiber, subF, negF};
const receipt = JSON.parse(fs.readFileSync(new URL("./regular-group-receipt.json", import.meta.url), "utf8"));
const mode = process.argv[2] || "fifth";
const same = (x, y) => JSON.stringify(x) === JSON.stringify(y);
function check(ok, label) { if (!ok) throw Error(label); }
if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) for (const curve of receipt.families) {
  if (mode === "fifth") {
    if (curve.name !== "Andrasek") continue;
    const E = symbolicFiber(curve);
    const zeroMark = E.mark([0]);
    const minusMark = E.mark(curve.marks[1]);
    const word = E.plus(zeroMark, E.plus(minusMark, minusMark));
    const x = E.tx(word, 2);
    const coefficients = {n: x.n.map(fmt), d: x.d.map(fmt)};
    check(same(coefficients, receipt.isolatedFifth), "group-law abscissa");
    const [q, r] = pdiv(x.n, x.d);
    check(same(q.map(fmt), receipt.isolatedDivision.Q), "quotient");
    check(same(r.map(fmt), receipt.isolatedDivision.R), "remainder");
    const result = integralSpecializations(x);
    check(result.upper === 44 && same(result.hits, [[3, "4870844"]]), "all-k integrality");
    console.log(curve.name, JSON.stringify(result));
  } else if (mode === "four" || mode === "five") {
    const z = symbolicWords(curve, mode === "four" ? 4 : 5);
    const got = {
      name: z.name,
      vectors: z.count,
      charts: z.out.length,
      polynomial: z.out.filter(s => s.polynomial).length,
      finite: z.out.filter(s => s.upper).length,
      maxThreshold: Math.max(...z.out.map(s => s.upper || 0)),
      hits: z.out.flatMap(s => s.hits || [])
    };
    const rows = mode === "four" ? receipt.radiusFour : receipt.radiusFive;
    check(same(got, rows.find(s => s.name === curve.name)), "all-parameter vector enumeration");
    if (mode === "five") {
      const hits = z.out.filter(t => t.hits?.length).map(t => [t.v,t.t,t.hits]);
      const expected = curve.name === "Sadowski" ? [] : [[[2,-1,2],2,[[3,"4870844"]]]];
      check(same(hits, expected), "exceptional vector");
    }
    console.log(JSON.stringify(got));
  } else if (mode === "finite" || mode === "origins") {
    const original = mode === "finite";
    const max = original ? 512 : 256;
    const radius = original ? 7 : 6;
    const z = rationalPublishedCharts(curve, max, 1, radius, 1, 1, original ? 3 : 4, original);
    const control = curve.name === "Andrasek" && original;
    check(z.good.length === Number(control), "extra curves");
    if (control) {
      check(z.good[0].p === 3, "fifth parameter");
      check(same(z.good[0].marks.map(m => m[0]), ["4","8","17","89","4870844"]), "five inputs");
    }
    if (!original) {
      const prior = receipt.recenterPool.find(v => v.name === curve.name).totals;
      check(z.sources === prior.sources && z.points === prior.points && z.possible === prior.origins, "origin counts");
    }
    console.log(JSON.stringify(z));
  } else if (mode === "rational") {
    const z = rationalPublishedCharts(curve, 160, 24, 6, 2, 24);
    const got = {name: z.name, sources: z.sources, points: z.points, possible: z.possible, max: z.max, good: z.good};
    check(same(got, receipt.rationalOrigins.find(t => t.name === curve.name)), "rational-parameter origins");
    console.log(JSON.stringify(got));
  } else {
    throw Error("Choose fifth, four, five, finite, origins, or rational");
  }
}
