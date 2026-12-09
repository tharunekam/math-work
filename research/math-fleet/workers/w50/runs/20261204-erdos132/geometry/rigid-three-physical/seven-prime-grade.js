'use strict';
const assert=require('node:assert/strict');
const {chart,primeList,finite}=require('./seven-prime.js');
function grade(M,packet,opt={}){
 const palette=packet.palette||7,C=chart(M,packet.chart,palette),K=C.K,{F,O,gcd,mon,sc,quotient,key,parse,mul,zero}=K;
 if(C.allBad||packet.identicallyFifthRim)return {model:packet.model,chart:packet.chart,wholeMarkedSetDegenerate:true,rows:[],unresolved:0};
 const source=[...packet.quadratics.map(r=>r.coefficients),...packet.genericWalls,...(packet.constantWalls||[])];
 const cache=new Map(),all=M.primes?M.primes():primeList(M.torsion);
 const getPrime=z=>{
  if(cache.has(z.p))return cache.get(z.p);const vals=new Map(),pol=new Map();
  const cv=c=>{const k=c.toJSON();if(!vals.has(k))vals.set(k,K.specialize(c,z.w,z.p,z.mod,z.inv));return vals.get(k);};
  const pv=a=>{const k=key(a);if(!pol.has(k))pol.set(k,a.map(cv));return pol.get(k);};
  const ev=(a,r)=>{let n=0;for(let j=a.length-1;j>=0;j--)n=(n*r+a[j])%z.p;return n;};
  const f={...z,pv,ev,reduce:(a,r)=>ev(pv(a),r)};cache.set(z.p,f);return f;
 };
 const shapeKeys=new Map();
 const sourceGroups=new Map();for(let i=0;i<source.length;i++){const p=parse(source[i]),k=key(p);if(!sourceGroups.has(k))sourceGroups.set(k,{p,indices:[]});sourceGroups.get(k).indices.push(i);}
 const gd=new Map();
 function common(a,b){
  if(!a.length||!b.length)return gcd(a,b);
  const k=key(a)+'|'+key(b);if(gd.has(k))return gd.get(k);
  // A unit gcd in a split residue field certifies coprimality whenever
  // the first (monic) polynomial remains integral of full degree.
  for(const z of all.slice(0,7)){
   let A,B;
   try{const R=getPrime(z);A=R.pv(a).slice();B=R.pv(b).slice();}catch(e){if(e.message==='prime denominator')continue;throw e;}
   while(B.length&&B.at(-1)===0)B.pop();
   while(B.length){const inv=z.inv(B.at(-1));while(A.length>=B.length){let i=A.length-B.length,c=A.at(-1)*inv%z.p;
     for(let j=0;j<B.length;j++)A[j+i]=z.mod(A[j+i]-c*B[j]);while(A.length&&!A.at(-1))A.pop();}
    [A,B]=[B,A];}
   if(A.length===1){gd.set(k,[O]);return [O];}break;
  }
  const r=gcd(a,b);gd.set(k,r);return r;
 }
 function components(P){
  let f=mon(P);const derivative=f.slice(1).map((a,i)=>mul(a,F(i+1)));
  f=mon(quotient(f,common(f,derivative))[0]);
  for(const b of C.bad){if(f.length<2)break;if(b.length<2)continue;const g=common(f,b);if(g.length>1)f=mon(quotient(f,g)[0]);}
  if(f.length<2)return [];
  let parts=[f];
  for(const d of C.D){if(!d.length)continue;const result=[];
   for(const a of parts){const k=common(a,d);if(k.length>1&&k.length<a.length)result.push(k,mon(quotient(a,k)[0]));else result.push(a);}
   parts=result;
  }
  return parts;
 }
 function grades(f){
  const k=key(f);if(shapeKeys.has(k))return shapeKeys.get(k);
  const det=C.D.map(d=>d.length&&common(f,d).length<f.length);
  let best=null,full=0,limit=opt.maxPrime||45000,maxTries=opt.attempts||3;
  for(const z of all){if(z.p>=limit)break;const R=getPrime(z);let a;
   try{a=R.pv(f);}catch(e){if(e.message==='prime denominator')continue;throw e;}
   let roots=[];if(a.length===2)roots=[z.mod(-a[0]*z.inv(a[1]))];
   else{for(let t=0;t<z.p;t++)if(R.ev(a,t)===0)roots.push(t);}
   if(roots.length!==f.length-1)continue;
   let cases=[];try{
    for(const r of roots){
     const S=C.S.map(t=>t.map(v=>R.reduce(v,r))),H=C.H.map(g=>R.reduce(g,r));
     if(!R.reduce(C.J,r)||new Set(H).size!==palette||H.includes(0)||det.some((v,i)=>v&&!R.reduce(C.D[i],r))){cases=[];break;}
     const g=finite(S,H,z.p);cases.push({root:r,...g});
    }
   }catch(e){if(e.message==='prime denominator')continue;throw e;}
   if(!cases.length)continue;full++;const upper=Math.max(...cases.map(s=>s.upper));
   if(!best||upper<best.upper)best={prime:z.p,pinPhase:z.w,roots:cases,upper};
   if(upper<17||full>=maxTries)break;
  }
  const q={coefficients:f,...(best||{upper:null,reason:'no complete good splitting prime in range'})};shapeKeys.set(k,q);return q;
 }
 const rows=[];let skipped=0;
 for(const r of sourceGroups.values()){const arr=components(r.p);if(!arr.length)skipped++;
  rows.push({indices:r.indices,components:arr.map(grades)});
 }
 const unresolved=[...shapeKeys.values()].filter(s=>s.upper===null||s.upper>=17);
 return {model:packet.model,chart:packet.chart,listedCarriers:source.length,uniqueCarriers:sourceGroups.size,
   deletedCarriers:skipped,gradedComponents:shapeKeys.size,unresolved:unresolved.length,rows};
}
module.exports={grade};
