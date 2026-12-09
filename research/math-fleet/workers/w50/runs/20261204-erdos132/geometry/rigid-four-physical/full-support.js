'use strict';
const assert=require('node:assert/strict'),{chart,primeList}=require('../rigid-three-physical/seven-prime.js');
function support(model,M,name,shallow){
 const C=chart(M,name,8),K=C.K,{F,plus,minus,times,sc,mon,quotient,gcd,key,O,Z,pw,sub,mul,div,zero}=K,J=C.J;
 assert(!C.allBad);const hues=C.H.map(h=>{const [q,r]=quotient(h,J);assert(!r.length);return q;});
 const P=M.pinPoints||[[Z,Z],...M.pins.map(([,i])=>[pw[i],pw[(M.torsion-i)%M.torsion]])],old=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){
  const v=mul(sub(P[i][0],P[j][0]),sub(P[i][1],P[j][1]));if(!old.some(h=>zero(sub(h,v))))old.push(v);
 }
 assert.equal(old.length,4);
 const first=1,second=[2,3,4].find(i=>!zero(sub(mul(P[first][1],P[i][0]),mul(P[first][0],P[i][1]))));
 assert(second!==undefined);const [u,v]=P[first],[s,t]=P[second],iv=div(O,sub(mul(v,s),mul(u,t)));
 const idx=new Map(),generics=[],gh=[],uv=[],finite=[],possibleHigh=[],walls=new Map(),carrier=new Map();
 const fast=M.primes?M.primes().slice(0,2):[],reductions=fast.map(()=>new Map());
 function common(a,b){
  if(!a.length||!b.length)return gcd(a,b);
  const A=key(a),B=key(b),label=A<B?A+'|'+B:B+'|'+A;if(idx.has(label))return idx.get(label);
  for(let i=0;i<fast.length;i++){
   const z=fast[i],cache=reductions[i],reduce=(f,k)=>{if(!cache.has(k))cache.set(k,f.map(c=>K.specialize(c,z.w,z.p,z.mod,z.inv)));return cache.get(k).slice();};
   let x,y;try{x=reduce(a,A);y=reduce(b,B);}catch(e){if(e.message==='prime denominator')continue;throw e;}
   // The monic candidate x keeps its degree, hence its roots are integral
   // at this good prime. A unit residue gcd implies a unit exact gcd.
   if(!x.at(-1))continue;while(y.length&&!y.at(-1))y.pop();
   while(y.length){const iv=z.inv(y.at(-1));while(x.length>=y.length){const j=x.length-y.length,c=x.at(-1)*iv%z.p;
    for(let k=0;k<y.length;k++)x[j+k]=z.mod(x[j+k]-c*y[k]);while(x.length&&!x.at(-1))x.pop();}[x,y]=[y,x];}
   if(x.length===1){idx.set(label,[O]);return [O];}break;
  }
  const g=gcd(a,b);idx.set(label,g);return g;
 }
 let checked=0;
 for(let a=0;a<8;a++)for(let b=0;b<8;b++)for(let c=0;c<8;c++){
  checked++;const f=plus(minus(hues[a],hues[b]),J),g=plus(minus(hues[a],hues[c]),J);
  const x=sc(iv,minus(sc(s,f),sc(u,g))),y=sc(iv,minus(sc(v,g),sc(t,f)));
  if(C.S.some(([p,q])=>!minus(x,p).length&&!minus(y,q).length))continue;
  const sp=C.S.map(([p,q])=>times(minus(x,p),minus(y,q)));
  if(sp.some(h=>!h.length))continue;
  const free=sp.slice(0,5).filter(q=>!old.some(h=>key(sc(h,times(J,J)))===key(q)));
  const high=new Set(free.map(key)).size>=4;
  const norm=minus(sp[0],C.H[a]);let polys=[mon(norm)];
  if(polys[0].length===1)continue;
  for(const j of [1,2,3,4,5].filter(i=>i!==first&&i!==second)){
   const forms=C.H.map(h=>minus(sp[j],h));if(forms.some(f=>!f.length))continue;
   const next=new Map();for(const f of polys)for(const h of forms){const p=common(f,h);if(p.length>1)next.set(key(p),p);}
   polys=[...next.values()];if(!polys.length)break;
  }
  if(!polys.length)continue;
  const n=a*64+b*8+c;
  if(!polys[0].length){generics.push(n);gh.push(high);uv.push([x,y]);}
  else{
   for(const p of polys){const k=key(p);if(!carrier.has(k))carrier.set(k,{p,ids:[]});carrier.get(k).ids.push(n);}
   finite.push(n);if(high)possibleHigh.push(n);
  }
 }
 let genericCap=generics.length;
 if(genericCap>=11){
  const edge=uv.map(([x,y],j)=>uv.slice(0,j).map(([u,v])=>{
   const d=times(minus(x,u),minus(y,v)),A=C.H.map(h=>minus(d,h));if(A.some(a=>!a.length))return true;
   for(const a of A){const p=mon(a);if(p.length>=2)walls.set(key(p),p);}return false;
  }));let best=0;
  function walk(sel,tail){best=Math.max(best,sel.length);for(let k=0;k<tail.length;k++){
    if(sel.length+tail.length-k<=best)break;const j=tail[k];if(sel.every(i=>edge[j][i]))walk([...sel,j],tail.slice(k+1));}}
  walk([],generics.map((_,i)=>i));genericCap=best;assert(genericCap<11);
 }
 const reqHigh=16-shallow,highSet=new Set(possibleHigh),genH=gh.filter(Boolean).length;
 const all=[...carrier.values()];let surviving=all.map((_,i)=>i),used=[];
 for(const prime of (M.primes?M.primes():primeList(M.torsion))){
  if(!surviving.length||used.length===2)break;const {p,w,mod,inv}=prime;let pp;
  try{pp=all.map(({p:a})=>a.map(c=>K.specialize(c,w,p,mod,inv)));}catch(e){if(e.message==='prime denominator')continue;throw e;}
  used.push(p);
  const memo=new Map();
  function compatible(i,j){
   const n=Math.min(i,j)*all.length+Math.max(i,j);if(memo.has(n))return memo.get(n);let A=pp[i].slice(),B=pp[j].slice();
   while(B.length){if(B.length===1){A=B;break;}const k=inv(B.at(-1));
    while(A.length>=B.length){const z=A.length-B.length,c=A.at(-1)*k%p;for(let t=0;t<B.length;t++)A[t+z]=mod(A[t+z]-c*B[t]);while(A.length&&!A.at(-1))A.pop();}
    [A,B]=[B,A];
   }
   const ok=A.length>=2;memo.set(n,ok);return ok;
  }
  surviving=surviving.filter(i=>{const ids=new Set();for(let j=0;j<all.length;j++)if(compatible(i,j))for(const n of all[j].ids)ids.add(n);
   return ids.size+generics.length>=11&&[...ids].filter(n=>highSet.has(n)).length+genH>=reqHigh;
  });
 }
 return {model,chart:name,palette:8,totalWords:checked,genericWords:generics,genericCap,genericPossiblyFull:genH,
   requiredOtherFull:reqHigh,nonemptyFiniteWords:finite.length,distinctCarriers:all.length,screeningPrimes:used,
   quadratics:surviving.map(i=>({coefficients:all[i].p,words:all[i].ids})),genericWalls:[...walls.values()]};
}
module.exports={support};
