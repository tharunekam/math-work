import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import * as three from '../../projective-grids/complete-three-fibers.mjs';
import * as fields from '../../projective-grids/nine-unrestricted-fibers.mjs';
import * as balanced from '../../projective-grids/balanced-pell-orbits.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
import {classPool,replacementPool,normalizedPools,jointSetup,jointScan,inheritedBucket} from './verify-mixed-pools.mjs';
function characterRows(sources,modules){
 const {root,factor}=modules('complete-three-fibers.mjs'),{field}=modules('nine-unrestricted-fibers.mjs');
 const max=BigInt(Number.MAX_SAFE_INTEGER),kernel=n=>factor(Number(n)).reduce((w,[p,e])=>e%2?w*BigInt(p):w,1n);
 const rows=[],details=[];
 const memo=new Map();
 for(const {abc,marks}of sources){
  const A=abc.map(BigInt),H=marks.map(BigInt);
  const ds=H.map(h=>{const z=A.map(a=>1n+a*h),k=z.map(v=>v<=max?kernel(v):null);
   for(let i=0;i<3;i++)if(k[i]===null){const a=k[(i+1)%3],b=k[(i+2)%3];if(a===null||b===null)throw Error('source squareclass');k[i]=field(a,b);}
   for(let i=0;i<3;i++)if(k[i]*root(z[i]/k[i])**2n!==z[i])throw Error('inexact source kernel');
   if(field(k[0],k[1])!==k[2])throw Error('source product');return k;
  });
  for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++){
   const first=[...new Set([1n,...ds[i]])],second=[...new Set([1n,...ds[j]])],signatures=[],index=new Map(),heights=[H[i],H[j]].map(Number);
   for(const a of first)for(const b of second){const key=[...heights,a,b].join(',');if(!memo.has(key))memo.set(key,classPool(heights,[a,b],10n**50n,modules));
    const P=memo.get(key);if(!P.length)continue;index.set([a,b].join(','),signatures.length);signatures.push({a,b,P});}
   const seen=new Set(),native=ds[i].map((a,k)=>[a,ds[j][k]].join(',')).sort().join('|');let n=0;
   for(let s=0;s<signatures.length;s++)for(let t=s;t<signatures.length;t++){const S=signatures[s],T=signatures[t],k=index.get([field(S.a,T.a),field(S.b,T.b)].join(','));if(k===undefined||k<t)continue;
    const V=signatures[k],p=[S,T,V],keys=p.map(r=>[r.a,r.b].join(',')).sort().join('|');
    if(seen.has(keys))throw Error('duplicate character triple');seen.add(keys);
    if(p.some(v=>v.P.length<p.filter(w=>w===v).length))continue;
    rows.push({abc:abc.map(Number),H:heights,pool:p.map(v=>v.P),characters:p.map(v=>[String(v.a),String(v.b)]),original:keys===native});n++;}
   details.push({abc:abc.map(String),heights,signatures:signatures.length,triples:n});
  }
 }
 return {rows,details,characterPools:memo.size};
}

function smallSignatureSeeds(H,bound){
 const max=1+Math.max(...H)*bound,spf=new Int32Array(max+1);for(let p=2;p<=max;p++)if(spf[p]===0){spf[p]=p;if(p*p<=max)for(let v=p*p;v<=max;v+=p)if(!spf[v])spf[v]=p;}
 const mix=z=>{z=Math.imul(z^(z>>>16),0x7feb352d);z=Math.imul(z^(z>>>15),0x846ca68b);return z^(z>>>16);};
 const sf=new Int32Array(max+1),h1=new Int32Array(max+1),h2=new Int32Array(max+1);sf[1]=1;
 for(let v=2;v<=max;v++){const p=spf[v],q=v/p;sf[v]=sf[q]%p===0?sf[q]/p:sf[q]*p;h1[v]=h1[q]^mix(2*p);h2[v]=h2[q]^mix(2*p+1);}
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a;},prod=(a,b)=>a*b/gcd(a,b)**2;
 const all=[];let collisions=0,comparisons=0;
 for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++){
  const [x,y]=[H[i],H[j]],hmap=new Map(),classes=[],buckets=new Map(),triples=[];
  for(let s=1;s<=bound;s++){
   const f=1+x*s,g=1+y*s,a=sf[f],b=sf[g],key=a+','+b;if(hmap.has(key))continue;
   const hash=h1[f]^h2[g],idx=classes.length;hmap.set(key,idx);classes.push([a,b,hash,s]);
   const bucket=buckets.get(hash);if(bucket)bucket.push(idx);else buckets.set(hash,[idx]);}
  for(let u=0;u<classes.length;u++)for(let v=u+1;v<classes.length;v++){comparisons++;const U=classes[u],V=classes[v],cand=buckets.get(U[2]^V[2]);if(!cand)continue;
    for(const w of cand){if(w<=v)continue;const W=classes[w];if(prod(U[0],V[0])!==W[0]||prod(U[1],V[1])!==W[1]){collisions++;continue;}
     triples.push([U,V,W].map(t=>[t[0],t[1],t[3]]));}}
  if(triples.length)all.push({H:[x,y],triples});
 }
 return {bound,comparisons,collisions,pairs:H.length*(H.length-1)/2,all};
}

function expandSmallSeeds(census,modules){
 const rows=[];let tables=0,choices=0;
 for(const g of census.all){const cache=new Map;
  for(const triple of g.triples){const pool=triple.map(([d,e,a])=>{const key=d+','+e;
   if(!cache.has(key))cache.set(key,classPool(g.H,[BigInt(d),BigInt(e)],10n**50n,modules));const r=cache.get(key);
   if(!r.includes(String(a)))throw Error('Seed coefficient missing');return r;});
   rows.push({H:g.H,abc:triple.map(t=>t[2]),pool}); choices+=pool.reduce((v,w)=>v*w.length,1);}
  tables+=cache.size;
 }return {rows,tables,choices};
}
function nativeRows(sources,modules){
 const rows=[];for(const r of sources){const a=r.abc.map(Number),H=r.marks.map(Number);for(let i=0;i<H.length;i++)for(let j=i+1;j<H.length;j++){const pair=[H[i],H[j]];rows.push({abc:a,H:pair,pool:a.map((v,k)=>replacementPool(pair,v,10n**50n,modules,a.filter((_,n)=>n!==k)))});}}
 return rows;
}
function classifyCrossSearch(plans,previous,heights,modules){
 const cc=characterRows(plans.first,modules),extra=cc.rows.filter(r=>!r.original),seeds=smallSignatureSeeds(plans.frequent,1250),small=expandSmallSeeds(seeds,modules);
 const inherited=[...nativeRows(plans.first,modules),...nativeRows(plans.second,modules),...extra,...small.rows];
 const X=jointSetup([...Array.from({length:4096},(_,i)=>String(i+1)),...heights]),hits=[...previous];
 for(const R of [extra,small.rows]){
   for(const r of R)hits.push(...jointScan(r,X).hits);
   for(const r of normalizedPools(R))hits.push(...jointScan(r,X,true).hits);
 }
 const shards=Array.from({length:17},(_,i)=>inheritedBucket(inherited,hits,i)),counts={},positive=[];
 for(const r of shards){for(const [k,n]of Object.entries(r.counts))counts[k]=(counts[k]??0)+n;positive.push(...r.strong);}
 positive.sort((a,b)=>a.abc.join(',').localeCompare(b.abc.join(',')));
 const found={rows:inherited.length,distinct:shards.reduce((n,r)=>n+r.count,0),counts,positive};
 return {characterVectorCount:cc.characterPools,nonNative:extra.length,seedHeightPairs:seeds.pairs,seedComparisons:seeds.comparisons,hashCollisions:seeds.collisions,seedPairsWithTriples:seeds.all.length,smallCharacterTriples:small.rows.length,smallTables:small.tables,smallChoices:small.choices,found};
}

const read=async p=>JSON.parse(await readFile(new URL(p,import.meta.url),'utf8'));
const mode=process.argv[2]||'search',first=(await read('../all-five-twist-pools/twist-inputs.json')).shapes;
const million=await read('../prescribed-height-factors/frequent-complete.json'),heights=(await read('../prescribed-height-factors/frequent-million.json')).heights.sort((a,b)=>a-b);
const five=await read('./five-source-search.json'),four=await read('./four-source-search.json');
const second=[...million,...five.positive].filter(r=>r.marks.length===4).map(r=>({abc:r.abc.map(String),marks:r.marks.map(q=>q[0])}));
const catalog=await read('../../pell-secant-orbits/source-models.json'),extra=[...new Set(catalog.flatMap(r=>r.marks))],receipt=await read('./cross-character-pools.json');
const modules=name=>({'complete-three-fibers.mjs':three,'nine-unrestricted-fibers.mjs':fields,'balanced-pell-orbits.mjs':balanced}[name]);
if(mode==='search')assert.deepEqual(classifyCrossSearch({first,second,frequent:heights},[...five.positive,...four.positive],extra,modules),receipt);
const results=[];for(const i of [0,50,100,150,200])results.push(...await read('./cross-fibers-'+i+'.json'));
if(mode==='fibers')for(const r of results)assert.deepEqual(genericCover(r.abc),r);
assert.ok(['search','fibers','summary'].includes(mode));
const existing=[...million,...await read('./alternative-fibers.json'),...await read('./four-source-fibers.json')];
const large=[await read('./wide-fiber.json'),await read('./second-wide-fiber.json')];
const lookup=new Map;const put=(r,x)=>lookup.set(r.abc.join(','),x);
for(const r of first)put(r,r.marks);
for(const r of large)put(r,[...new Set(r.runs.flatMap(v=>v.solutions))]);
for(const r of [...existing,...results])put(r,r.marks.map(v=>v[0]));
const distribution={};let increased=0;for(const r of receipt.found.positive){const X=lookup.get(r.abc.join(','));assert.ok(X);assert.ok(r.marks.every(([x])=>X.includes(x)));
 for(const s of X){const n=r.abc.reduce((y,a)=>y*(1n+BigInt(s)*BigInt(a)),1n);assert.equal(three.root(n)**2n,n);}
 distribution[X.length]=(distribution[X.length]||0)+1;if(X.length>r.marks.length)increased++;
}
assert.equal(results.length,207);assert.equal(increased,3);assert.deepEqual(distribution,{3:280,4:59,5:11});
console.log(JSON.stringify({distinct:receipt.found.distinct,allHeight:distribution,increased}));
