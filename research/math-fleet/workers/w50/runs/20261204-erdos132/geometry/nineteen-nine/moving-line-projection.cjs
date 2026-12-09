'use strict';
const {pp}=require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const {smallFactors}=require('../../certificates/nine-core-nine/fields/moving-factorization.js');
const {linePatterns}=require('./seven-line-patterns.cjs');
const {trim,add,sub,scale,mul,gcd,primitive,quotient}=pp;
const sq=a=>mul(a,a);
function igcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;}
function affineChart(row){const {pos,B}=row,free=B.map((r,i)=>r?-1:i).filter(x=>x>=0);if(free.length!==2)throw Error('source needs a projective line');
 const [z,c]=free,L=B.reduce((d,r,i)=>r?d/igcd(d,BigInt(r[i]))*BigInt(r[i]):d,1n);
 const lengths=B.map((r,i)=>r?trim([-BigInt(r[c])*L/BigInt(r[i]),-BigInt(r[z])*L/BigInt(r[i])]):i===c?[L]:[0n,L]);
 return {lengths,A:pos.map(k=>k?lengths[k-1]:[])};
}
function fractionKey(a,b){if(!a.length)return '0';const g=gcd(a,b),u=quotient(a,g),v=quotient(b,g),d=u.concat(v).reduce(igcd,0n)*(v.at(-1)<0n?-1n:1n);return u.map(x=>x/d).join(',')+'/'+v.map(x=>x/d).join(',');}
function project(row,cap){const {lengths,A}=affineChart(row),n=A.length,q=lengths.length,old=lengths.map(sq),budget=cap-q;
 if(budget<0||budget>1)throw Error('moving line grade supports at most one fresh length');
 const oldSq=A.map(sq),generic=new Map(),support=new Map(),cache=new Map();
 const factor=a=>{if(a.length<=1)return [];const f=primitive(a),s=f.join(',');if(!cache.has(s))cache.set(s,smallFactors(f).filter(v=>v.length>=2));return cache.get(s);};
 let generated=0,validGeneric=0;
 for(let i=0;i<2+2*budget;i++)for(let j=i+1;j<2+2*budget;j++)for(const f of old)for(const g of old){
  const D=scale(sub(A[j],A[i]),2),U=add(sub(oldSq[j],oldSq[i]),sub(f,g));if(!D.length)throw Error('identical marked sites');
  const W=A.map((p,k)=>add(mul(D,add(f,sub(oldSq[k],oldSq[i]))),scale(mul(U,sub(A[i],p)),2)));
  if(W.some(v=>!v.length))continue;generated++;
  const O=old.map(s=>mul(D,s)),oldTags=new Set(O.map(v=>v.join(','))),fresh=[],seen=new Set();
  for(const w of W){const tag=w.join(',');if(!oldTags.has(tag)&&!seen.has(tag)){seen.add(tag);fresh.push(w);}}
  if(fresh.length<=budget){validGeneric++;const D2=sq(D),height=sub(mul(f,D2),sq(sub(U,mul(A[i],D)))),tag=fractionKey(U,D)+';'+fractionKey(height,D2);
    generic.set(tag,height.length?2:1);continue;
  }
  const critical=budget?fresh.slice(0,2):fresh.slice(0,1),diffs=critical.flatMap(v=>O.map(s=>sub(v,s)));if(budget)diffs.push(sub(critical[0],critical[1]));
  const candidates=new Map();for(const delta of diffs)for(const poly of factor(delta))candidates.set(poly.join(','),poly);
  for(const [key,P] of candidates){if(support.has(key))continue;
   const eq=(a,b)=>{const s=sub(a,b);return !s.length||gcd(s,P).length===P.length;};
   if(eq(D,[])||old.some((o,h)=>eq(o,[])||old.slice(0,h).some(p=>eq(p,o))))continue;
   if(W.some(w=>eq(w,[])))continue;
   const novel=[];for(const w of W){if(O.some(o=>eq(o,w))||novel.some(v=>eq(v,w)))continue;novel.push(w);if(novel.length>budget)break;}
   if(novel.length<=budget)support.set(key,P);
  }
 }
 return {count:generated,validGeneric,generic:[...generic.entries()],genericUpper:n+[...generic.values()].reduce((a,b)=>a+b,0),factors:[...support.values()].map(f=>f.map(String))};
}
module.exports={affineChart,project};
if(require.main===module){const [n,q,c,i]=process.argv.slice(2).map(Number),row=linePatterns(n,q).free[i];console.log(JSON.stringify(project(row,c)));}
