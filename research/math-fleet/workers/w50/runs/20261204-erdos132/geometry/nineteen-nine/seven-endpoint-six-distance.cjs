'use strict';
const fs=require('node:fs'),path=require('node:path');
const {rangeProp}=require('./branch-endpoints.cjs');
const {angleTest}=require('../../certificates/seventeen-diameter-graphs/convex-angle-order.js');
const geo=require('../../certificates/seventeen-diameter-graphs/verify_twelve_strong.js');
const alg=require('./seven-endpoint-distance-algebra.cjs');
const {candidates,grade}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {verifyFibers}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {smallFactors}=require('../../certificates/nine-core-nine/fields/moving-factorization.js');
function gradeSmallCycles(patterns){const r=rangeProp,a=angleTest(7,7,true),check=geo.testPrincipal(()=>false),cache=new Map();
 const edges=[];for(let i=0;i<7;i++)for(let j=i+1;j<7;j++)edges.push([i,j]);
 const result=[];
 for(const [i,word] of patterns.entries())for(const c of new Set(word)){
  const diam=edges.filter((_,j)=>word[j]===c);if(diam.length!==7)continue;
  const adj=Array.from({length:7},()=>[]);for(const [a,b] of diam){adj[a].push(b);adj[b].push(a);}if(adj.some(v=>v.length!==2))continue;
  const cyc=[0,adj[0][0]];while(cyc.length<7){const v=adj[cyc.at(-1)].find(k=>!cyc.includes(k));if(v===undefined)break;cyc.push(v);}
  if(cyc.length!==7||!adj[cyc.at(-1)].includes(0))continue;
  const hull=[];for(let h=0;h<7;h++)hull[h*3%7]=cyc[h];
  const W=edges.map(([a,b])=>word[edges.findIndex(([j,k])=>j===Math.min(hull[a],hull[b])&&k===Math.max(hull[a],hull[b]))]);
  const hues=[...new Set(W)].filter(v=>v!==c),ok=[];const D=edges.filter((_,j)=>W[j]===c);
  function visit(rank,left){if(left.length){for(const v of left)visit([...rank,v],left.filter(q=>q!==v));return;}
    const A=[...rank,c],dom=W.map(v=>1<<A.indexOf(v)),raw=r({m:7,w:D,seed:dom},7,A.length);
    if(!raw.ok)return;const angle=a(raw.domains,raw.circles);if(angle)return;
    const why=check(7,raw.domains,cache,geo.gram);if(why)return;ok.push(A);
  }
  visit([],hues);result.push({i,c,hull,W,ok});
 }
 return result;
}
function primeWitness(f){
 const n=f.length-1;for(const p of [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199]){
  const mod=a=>(a%p+p)%p,inv=a=>{let y=1,e=p-2;for(;e;e>>=1,a=mod(a*a))if(e&1)y=mod(y*a);return y;};
  const trim=a=>{while(a.length&&!a.at(-1))a.pop();return a;};const poly=trim(f.map(x=>Number((BigInt(x)%BigInt(p)+BigInt(p))%BigInt(p))));
  if(poly.length!==f.length)continue;
  function rem(a,b){a=a.slice();while(a.length>=b.length){let s=a.length-b.length,c=mod(a.at(-1)*inv(b.at(-1)));for(let j=0;j<b.length;j++)a[s+j]=mod(a[s+j]-c*b[j]);trim(a);}return a;}
  const subtract=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)-(b[i]||0))));
  function multiply(a,b){if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=mod(r[i+j]+a[i]*b[j]);return rem(trim(r),poly);}
  const pow=a=>{let b=[1],e=p;for(;e;e>>=1,a=multiply(a,a))if(e&1)b=multiply(b,a);return b;};function gcd(a,b){while(b.length)[a,b]=[b,rem(a,b)];return a;}
  let x=[0,1],ok=true;for(let d=1;d<=n;d++){x=pow(x);let h=subtract(x,[0,1]);if(d===n){if(h.length)ok=false;}else if(n%d===0&&gcd(poly,h).length>1){ok=false;break;}}
  if(ok)return p;
 }return null;
}
function reducePalette(f,polys){
 const gcd=(a,b)=>{if(a<0n)a=-a;if(b<0n)b=-b;while(b)[a,b]=[b,a%b];return a;};
 const normalize=(a,b)=>{if(!b)throw Error('zero denominator');let g=gcd(a,b);if(b<0n)g=-g;return [a/g,b/g];};
 const parse=s=>{let q=String(s).split('/');return normalize(BigInt(q[0]),BigInt(q[1]||'1'));};
 const div=(a,b)=>normalize(a[0]*b[1],a[1]*b[0]),sub=(a,b)=>normalize(a[0]*b[1]-b[0]*a[1],a[1]*b[1]),mul=(a,b)=>normalize(a[0]*b[0],a[1]*b[1]);const put=([a,b])=>b===1n?String(a):a+'/'+b;
 const P=f.map(parse);function reduce(poly){let r=poly.map(parse);
   while(r.length>=P.length){const t=r.length-P.length,h=div(r.at(-1),P.at(-1));for(let j=0;j<P.length;j++)r[t+j]=sub(r[t+j],mul(h,P[j]));while(r.length&&!r.at(-1)[0])r.pop();}
   return Array.from({length:P.length-1},(_,i)=>put(r[i]||[0n,1n]));}return {f:P.map(a=>put(div(a,P.at(-1)))),lengths:polys.map(reduce)};
}
function gradeField(id,q,pattern,spec){
 const rec=reducePalette(q,spec.polys);let p=1009;
 for(let k=0;k<50;k++){
  const c=candidates(pattern,rec,p);let proof;
  try{proof=verifyFibers(pattern,rec,c,true);}catch(e){
   if(!/accidental|collid|collapsed|residue mismatch/.test(e.message))throw e;p=c.p+2;continue;
  }
  const totalCandidates=c.nonpins.length;c.nonpins=c.nonpins.filter(z=>z.fresh.length===1||z.fresh.length===2);
  const hist=grade(c,25,8);
  return {id,q,prime:c.p,root:c.z,totalCandidates,nonpins:c.nonpins.length,injectivity:proof,
   maximum:Math.max(...Object.keys(hist).map(Number)),size15:hist[15]??null};
 }
 throw Error('no good residue for '+id);
}
function replay(patterns){
 const tested=gradeSmallCycles(patterns),fields=[];
 for(const row of tested){
  const orders=row.ok.filter(r=>alg.rowCone(alg.fullGramRows(row.W,r).rows).ok);if(!orders.length)continue;
  const order=orders[0],extra=[],pattern=row.W.map(v=>order.indexOf(v));let cell;
  for(let i=0;i<10;i++){
   cell=alg.algebraMatrices(row.W,order,extra);
   if(cell.source===cell.target)break;
   const more=alg.extraColon(cell);if(!more.length)throw Error('uncut component');extra.push(...more);
  }
  const spec=alg.spectralRecord(alg.normalizeByLargest(alg.projectiveAlgebra(cell)));
  const factors=primeWitness(spec.f)?[spec.f]:smallFactors(spec.f.map(BigInt)).map(f=>f.map(String));
  fields.push({i:row.i,order,spec,grades:factors.map(q=>gradeField(row.i,q,pattern,spec))});
 }
 return {marked:tested.length,convexSurvivors:tested.filter(t=>t.ok.length).length,fields};
}
if(require.main===module){
 const P=JSON.parse(fs.readFileSync(path.join(process.argv[2],'certificates/L7.json'),'utf8')).patterns;
 const actual=replay(P),expected=require('./seven-endpoint-six-distance.json');
 // Normalization weights are arbitrary-precision integers in the algebra and serialized as decimal strings.
 const stringify=v=>JSON.stringify(v,(_,x)=>typeof x==='bigint'?String(x):x);
 if(stringify(actual)!==JSON.stringify(expected))throw Error('degree-three field replay mismatch');
 console.log('PASS',actual.marked,'marked cycles,',actual.fields.length,'finite spectra');
}
module.exports={gradeSmallCycles,reducePalette,primeWitness,replay};
