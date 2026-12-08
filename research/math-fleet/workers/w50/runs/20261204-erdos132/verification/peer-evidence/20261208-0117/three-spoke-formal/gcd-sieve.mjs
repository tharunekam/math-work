// Standalone exact checker. Run with node two-gaps.mjs; no external data required.
const trim=a=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe coefficient');a=a.slice();while(a.length&&a[a.length-1]===0)a.pop();return a};
const add=(p,q,k=1)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0)+k*(q[i]||0)));
const mul=(a,b)=>{let c=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=(c[i+j]||0)+a[i]*b[j];return trim(c)};
const scale=(p,n)=>trim(p.map(x=>n*x));
function gcdInt(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a)}
function prim(p){p=trim(p);if(!p.length)return [];let g=p.reduce(gcdInt,0)*Math.sign(p[p.length-1]);return p.map(x=>x/g)}
function profiles(r,s,t){
 const g=r+s-t,den=4*r*s-g*g,P=[],lev=[[],[1],[0,1]];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){
  const h=lev[i],u=add(h,lev[j],-1),v=add(h,lev[k],-1);
  const L=add(add(scale(u,2*r*s-g*s),scale(v,2*r*s-g*r)),scale(h,-den));
  const Q=add(add(scale(mul(u,u),s),scale(mul(u,v),-g)),scale(mul(v,v),r));
  P.push({idx:9*i+3*j+k,i,j,k,L,Q,u,v,r,s,g,den});
 }return P;
}
function values(P){const n=P.length,r=P[0].r,s=P[0].s,g=P[0].g,den=P[0].den,N0=r*s*(r+s-g);
 function E(i,j){const u=add(P[i].u,P[j].u,-1),v=add(P[i].v,P[j].v,-1);return add(add(scale(mul(u,u),s),scale(mul(u,v),-g)),scale(mul(v,v),r))}
 const ep=P.map((_,i)=>P.map((_,j)=>E(i,j)));
 function bank(i,j,a){const e=ep[i][j],w=a*den;const hit=P.map(z=>{const l=add(P[i].L,z.L,-1),q=add(P[i].Q,z.Q,-1);return add(mul(e,mul(l,l)),scale(mul(q,q),-w))});
  function label(k,l){const ekl=ep[k][l],pre=add(scale(add(ekl,P[i].Q,-1),w),scale(e,-N0));
   return [1,3].map(h=>add(scale(ekl,a),scale(e,-h))).concat([[],[1],[0,1]].map(h=>{const q=add(P[i].L,scale(h,den));return add(mul(pre,pre),scale(mul(e,mul(q,q)),-w))}));
  }return {hit,label,e,w}
 }
 return {bank};
}
function residueZero(p,f){
 if(!p.length)return true;if(!f.length)return false;
 let a=p.map(BigInt),b=f.map(BigInt);while(a.length>=b.length){let t=a.at(-1),d=a.length-b.length,den=b.at(-1);for(let i=0;i<a.length;i++)a[i]*=den;
 for(let i=0;i<b.length;i++)a[d+i]-=t*b[i];while(a.length&&a.at(-1)===0n)a.pop();}
 return !a.length;
}
function relaxed(take,edges,i,j){
 if(!take.includes(i)||!take.includes(j))return false;
 const pool=take.filter(k=>k!==i&&k!==j&&edges(i,k)&&edges(j,k));
 const tri=(V,ok)=>V.some((x,b)=>V.slice(b+1).some((y,c)=>ok(x,y)&&V.slice(b+c+2).some(z=>ok(x,z)&&ok(y,z))));
 return pool.length>=4&&tri(pool,(x,y)=>edges(x,y)!==0)&&tri(take,(x,y)=>(edges(x,y)&2)!==0);
}
const bigTrim=p=>{p=p.slice();while(p.length&&!p.at(-1))p.pop();return p};
function primitiveBig(p){p=bigTrim(p);if(!p.length)return p;const abs=n=>n<0n?-n:n,G=(x,y)=>{x=abs(x);y=abs(y);while(y)[x,y]=[y,x%y];return x};const div=p.reduce(G,0n)*(p.at(-1)<0n?-1n:1n);return p.map(x=>x/div)}
const Gcache=new Map();
function gcdP(p,q){let ka=prim(p).join(':'),kb=prim(q).join(':'),key=ka<kb?ka+'|'+kb:kb+'|'+ka;if(Gcache.has(key))return Gcache.get(key);
let a=primitiveBig(p.map(BigInt)),b=primitiveBig(q.map(BigInt));while(b.length){if(a.length<b.length){[a,b]=[b,a];continue}const z=a.length-b.length,lc=a.at(-1),d=b.at(-1);a=primitiveBig(a.map((v,k)=>d*v-lc*(k<z?0n:b[k-z])));}const v=a.map(x=>Number(x));if(v.some(x=>!Number.isSafeInteger(x)))throw Error('large gcd');Gcache.set(key,v);return v}
function divPoly(P,F){let a=prim(P).map(BigInt),b=prim(F).map(BigInt),q=[];while(a.length>=b.length){const k=a.length-b.length,c=a.at(-1)/b.at(-1);if(c*b.at(-1)!==a.at(-1))throw Error('noninteger quotient');q[k]=c;for(let j=0;j<b.length;j++)a[k+j]-=c*b[j];a=bigTrim(a)}if(a.length)throw Error('inexact quotient');return prim(Array.from(q,v=>Number(v||0n)))}
function shifted(P){let a=[];for(let k=P.length-1;k>=0;k--)a=add(mul(a,[1,1]),[P[k]]);return a}
function excludePos(P){const a=shifted(P);return a.length>0&&(a.every(x=>x>=0)||a.every(x=>x<=0))}
const targets=[[-2,1],[-3,1],[-3,2],[-4,1],[1,-6,6],[1,4,1],[6,-6,1]];
function sieve(shape){const P=profiles(...shape),data=values(P),ret={cases:0,initial:0,branches:0,rejectedByPos:0,rejectedByE:0,rejectedBySize:0,rejectedByTriangles:0,splits:0,survivors:[],genericPass:0};for(let i=0;i<27;i++)for(let j=0;j<i;j++)for(let a of [1,3]){
 const q=data.bank(i,j,a);if(!q.e.length)continue;
 const rows=P.map((_,k)=>k),generic=rows.filter(k=>!q.hit[k].length);
 const memoE=new Map();function expr(u,v){let k=u*27+v;if(!memoE.has(k))memoE.set(k,q.label(u,v));return memoE.get(k)}
 const seeds=new Map();function addSeed(p){p=prim(p);if(p.length>=2)seeds.set(p.join(','),p)};for(const p of q.hit)addSeed(p);
 if(generic.length>=6&&generic.includes(i)&&generic.includes(j)){for(const k of generic)for(const l of generic)if(l<k)for(const r of expr(k,l))addSeed(r);
 const result=relaxed(generic,(u,v)=>{const vals=expr(u,v);return (vals.slice(0,2).some(z=>z.length===0)?1:0)|(vals.slice(2).some(z=>z.length===0)?2:0)},i,j);if(result)ret.genericPass++}
 const tested=new Map();function run(f){const key=f.join(',');if(tested.has(key))return;tested.set(key,true);ret.branches++;
  if(excludePos(f)){ret.rejectedByPos++;return}if(residueZero(q.e,f)){ret.rejectedByE++;return}
  const divisors=new Map();function could(poly){const g=gcdP(poly,f);if(g.length>1&&g.length<f.length)divisors.set(g.join(','),g);return g.length>1}
  const take=rows.filter(k=>could(q.hit[k]));if(take.length<6||!take.includes(i)||!take.includes(j)){ret.rejectedBySize++;return}
  const masks=new Map();function adj(u,v){const tag=u*27+v;if(!masks.has(tag)){const rs=expr(u,v),ins=rs.slice(0,2).some(could),ext=rs.slice(2).some(could);masks.set(tag,(ins?1:0)|(ext?2:0))}return masks.get(tag)}
  if(!relaxed(take,adj,i,j)){ret.rejectedByTriangles++;return}
  if(targets.some(t=>String(t)===key)){ret.survivors.push({i,j,a,f});return}
  for(const t of targets){const z=gcdP(t,f);if(z.length>1&&z.length<f.length)divisors.set(z.join(','),z)}
  if(!divisors.size)throw Error('unrecognised irreducible '+JSON.stringify({shape,i,j,a,f}));
  const g=divisors.values().next().value;ret.splits++;run(g);run(divPoly(f,g));
 }
 ret.initial+=seeds.size;for(const f of seeds.values())run(f);ret.cases++;
 }return ret}
// Every stratum admitted by the algebraic sieve has radius-gap ratio
// in Q(sqrt(3)). Triples [x,y,z] represent (x+y*sqrt(3))/z, z>0.
const absI=x=>x<0n?-x:x;
function gcdI(a,b){a=absI(a);b=absI(b);while(b)[a,b]=[b,a%b];return a}
function F(x,y=0n,z=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);z=BigInt(z);if(!z)throw Error('zero denominator');let d=gcdI(gcdI(x,y),z)*(z<0n?-1n:1n);return [x/d,y/d,z/d]}
function A(x,y){x=F(x);y=F(y);return F(x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2])}
function N(x){x=F(x);return F(-x[0],-x[1],x[2])}
function S(x,y){return A(x,N(y))}
function M(x,y){x=F(x);y=F(y);return F(x[0]*y[0]+3n*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2])}
function I(x){x=F(x);return F(x[0]*x[2],-x[1]*x[2],x[0]**2n-3n*x[1]**2n)}
function sg(x){x=F(x);const [a,b]=x;const s=z=>z===0n?0:z>0n?1:-1;if(!a)return s(b);if(!b||s(a)===s(b))return s(a);return s(a)*s(a*a-3n*b*b)}
function poly(p,x){return p.reduceRight((v,c)=>A(M(v,x),c),F(0))}
function exactRoots(p){
 const k=p.join(',');let rr;
 if(p.length===2)rr=[F(-p[0],0,p[1])];
 else if(k==='1,4,1')rr=[F(-2,1),F(-2,-1)];
 else if(k==='6,-6,1')rr=[F(3,1),F(3,-1)];
 else if(k==='1,-6,6')rr=[F(3,1,6),F(3,-1,6)];
 else throw Error('unrecognized residual polynomial '+p);
 if(rr.length!==p.length-1||rr.some(t=>sg(poly(p,t)))||rr.length===2&&!sg(S(rr[0],rr[1])))throw Error('root check');
 return rr.filter(t=>sg(S(t,1))>0);
}
function exactPhysical(shape,cert){
 const P=profiles(...shape),v=values(P),r=shape[0],s=shape[1],den=P[0].den,g=P[0].g,N0=r*s*(r+s-g);
 const counts={},witnesses={};let tests=0;
 for(const row of cert.algebraic){const{i,j,a,f}=row,q=v.bank(i,j,a);
  for(const t of exactRoots(f)){
   tests++;
   const E=poly(q.e,t),B2=M(a*den,I(E)),w=a*den;if(sg(B2)<=0)continue;
   // sign of C + sqrt(B2)*D, retaining the positive branch
   function mix(C,D){const c=sg(C),d=sg(D);if(!c)return d;if(!d||c===d)return c;return c*sg(S(M(C,C),M(B2,M(D,D))))}
   const ell0=M(A(N0,M(B2,poly(P[i].Q,t))),I(den)),ell1=M(poly(P[i].L,t),I(den)),h=[0,1,t];
   const diff=(k,x)=>mix(S(ell0,x),A(ell1,h[k]));
   if(diff(0,0)<=0||diff(2,3)>=0||h.some((_,k)=>!diff(k,1)))continue;
   const take=P.map((_,k)=>k).filter(k=>!mix(poly(add(P[i].L,P[k].L,-1),t),poly(add(P[i].Q,P[k].Q,-1),t)));
   const memo=new Map;const edges=(k,l)=>{const key=k+','+l;if(memo.has(key))return memo.get(key);
    const u=poly(add(P[k].u,P[l].u,-1),t),v=poly(add(P[k].v,P[l].v,-1),t);
    const e=A(S(M(s,M(u,u)),M(g,M(u,v))),M(r,M(v,v)));const dist=M(M(B2,e),I(den));
    const mask=(!sg(S(dist,1))||!sg(S(dist,3))?1:0)|(h.some((_,b)=>!diff(b,dist))?2:0);
    memo.set(key,mask);return mask;
   };
   if(!relaxed(take,edges,i,j))continue;
   let tag='';
   for(const [name,lev] of [['rational',[F(1,0,4),F(3,0,4),F(7,0,4)]],['quadratic',[F(2,-1,2),F(1,0,2),F(2,1,2)]]])if(lev.every((x,k)=>!diff(k,x)))tag=name;
   if(!tag)throw Error('unrecognized realized palette');
   counts[tag]=(counts[tag]||0)+1;witnesses[tag]={i,j,a,t:t.map(String),eligibleProfiles:take};
  }
 }
 return {tests,counts,witnesses};
}


const result=[[1,1,1],[1,1,3],[3,3,1]].map(shape=>{const row=sieve(shape);
 if(row.genericPass)throw Error('generic branch survived');
 const physical=exactPhysical(shape,{algebraic:row.survivors});
 const rootCounts={};for(const v of row.survivors){const k=v.f.join(',');rootCounts[k]=(rootCounts[k]||0)+1}
 return {shape,...row,survivors:row.survivors.length,rootCounts,physical};});
console.log(JSON.stringify(result,null,2));
