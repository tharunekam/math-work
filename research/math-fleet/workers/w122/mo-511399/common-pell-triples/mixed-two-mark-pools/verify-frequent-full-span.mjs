import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import * as three from '../../projective-grids/complete-three-fibers.mjs';
import * as fields from '../../projective-grids/nine-unrestricted-fibers.mjs';
import * as single from '../../projective-grids/single-orbit-exponent-sieve.mjs';
import * as balanced from '../../projective-grids/balanced-pell-orbits.mjs';
function tripleClasses(sources,M){
 const {root,factor,powmod,inv,mod}=M('complete-three-fibers.mjs'),{field}=M('nine-unrestricted-fibers.mjs');
 const max=BigInt(Number.MAX_SAFE_INTEGER),kernel=x=>factor(Number(x)).reduce((a,[p,e])=>e%2?a*BigInt(p):a,1n),rows=[];
 const small=[64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169];
 const cache=new Map();
 for(const {abc,marks} of sources){const A=abc.map(BigInt),H=marks.map(BigInt),nonzero=H.map(h=>A.map(a=>1n+a*h));
  const ds=nonzero.map(z=>{const k=z.map(v=>v<=max?kernel(v):null);for(let i=0;i<3;i++)if(k[i]===null){k[i]=field(k[(i+1)%3],k[(i+2)%3]);}if(k.some((d,i)=>root(z[i]/d)**2n*d!==z[i])||field(k[0],k[1])!==k[2])throw Error('Bad source kernel');return k;});
  for(let k=2;k<H.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){
    const idx=[i,j,k],B=idx.map(i=>H[i]),space=idx.map(t=>[...new Set([1n,...ds[t]])]);
    const nat=new Set(A.map((_,a)=>idx.map(t=>String(ds[t][a])).join(',')));
    const main={abc:abc.map(String),H:B.map(Number),classes:[],eliminated:[],total:0};
    const primes=new Set();for(const n of [...B,...[B[1]-B[0],B[2]-B[0],B[2]-B[1]],...idx.flatMap(t=>nonzero[t].filter(n=>n<=max))])for(const [p]of factor(Number(n)))if(p>2)primes.add(BigInt(p));
    const pair=[[0,1],[0,2],[1,2]];
    function ob(D){for(const p of primes){let x=null;
     for(let h=0;h<3;h++){
      if(B[h]%p===0n&&(D[h]%p===0n||powmod(D[h]%p,(p-1n)/2n,p)!==1n))return String(p);
      if(D[h]%p===0n){if(B[h]%p===0n)return String(p);const f=mod(-inv(B[h]%p,p),p);if(x!==null&&x!==f)return String(p);x=f;}}
     for(const [l,r]of pair)if(B[l]%p===B[r]%p&&B[l]%p!==0n&&powmod(D[l]*D[r]%p,(p-1n)/2n,p)===p-1n){const z=mod(-inv(B[l]%p,p),p);if(x!==null&&x!==z)return String(p);x=z;}
     if(x!==null&&B.some((h,t)=>{const v=(1n+h*x)%p;return v!==0n&&(D[t]%p===0n||powmod(v*D[t]%p,(p-1n)/2n,p)!==1n);}))return String(p);}
     for(const m of small){const p=BigInt(m),tables=D.map(d=>{const n=Number(d%p),key=m+','+n;if(!cache.has(key)){const t=new Uint8Array(m);for(let y=0;y<m;y++)t[n*y*y%m]=1;cache.set(key,t);}return cache.get(key);}),R=B.map(h=>Number(h%p));let yes=false;for(let x=0;x<m&&!yes;x++)yes=R.every((h,t)=>tables[t][(1+h*x)%m]);if(!yes)return String(m);}
     return null;}
    for(const a of space[0])for(const b of space[1])for(const c of space[2]){main.total++;const D=[a,b,c],key=D.join(','),o=ob(D),f={ds:D.map(String),native:nat.has(key)};if(o)main.eliminated.push({...f,modulus:o});else main.classes.push(f);}
    rows.push(main);
  }
 }
 return rows;}

function newFields(groups,M){
 const {factor}=M('complete-three-fibers.mjs'),{field,period}=M('nine-unrestricted-fibers.mjs'),cache=new Map(),pairs=[[0,1],[0,2],[1,2]],out=[];
 const kernel=v=>factor(v).reduce((z,[p,e])=>e%2?z*BigInt(p):z,1n);
 for(const g of groups){const K=g.H.map(kernel);
  for(const c of g.classes){const ds=c.ds.map(BigInt),D=pairs.map(([i,j])=>field(field(K[i],K[j]),field(ds[i],ds[j])));
   const per=D.map(d=>{const key=String(d);if(!cache.has(key))cache.set(key,period(d,3000));const k=cache.get(key);return Number.isFinite(k)?k:1e12;});
   if(!D.includes(1n)&&Math.min(...per)>=1e12)for(let i=0;i<3;i++){const v=period(D[i],100000);if(Number.isFinite(v))per[i]=v;}
   out.push({abc:g.abc,X:g.H,ds:c.ds,D:D.map(String),per});}
 }return out;}

function solveCharacterClass(row,M){
 const {solve,checkAll}=M('complete-three-fibers.mjs'),{balancedOrbits}=M('balanced-pell-orbits.mjs'),{firstSieve}=M('single-orbit-exponent-sieve.mjs');
 const {X:H,ds,D,per}=row;
 if(D.includes('1')){const z=solve(H,ds,true);checkAll(H,[z],[ds]);return {method:'split',solutions:z.sol};}
 const omitted=per.indexOf(Math.max(...per)),center=[2,1,0][omitted],order=[center,...[0,1,2].filter(k=>k!==center)],P=[[0,1],[0,2],[1,2]],hh=order.map(i=>H[i]),dd=order.map(i=>ds[i]);
 if([...per].sort((a,b)=>a-b)[1]<=500&&2n*BigInt(hh[1])*BigInt(hh[2])!==BigInt(hh[0])*(BigInt(hh[1])+BigInt(hh[2]))){
  const cost=P.reduce((n,[j,k],i)=>i===omitted?n:n*balancedOrbits(BigInt(D[i]),BigInt(Math.abs(H[j]-H[k]))).rs.length,1);
  if(cost<=400){try{const z=solve(hh,dd,true),v=checkAll(hh,[z],[dd]);return {method:'paired',order,checks:v.pairs,solutions:z.sol};}catch(e){if(!String(e).includes('inconclusive precision'))throw e;}}
 }
 let result;try{result=firstSieve(row,251,15,200000,balancedOrbits);}
 catch(e){if(!String(e).includes('has not reached'))throw e;result=firstSieve(row,65000,850,200000,balancedOrbits);}
 return {method:'single',orbits:result.orbits,stage:result.at,checks:result.work,solutions:result.solutions};
}


function censusTripleSpan(groups,fields,runs,root){
 let cursor=0,tests=0,allValid=0;const result=[],newModels=new Map(),totals={};
 for(const g of groups){const coeffs=new Set;for(const v of g.classes){const f=fields[cursor],run=runs[cursor++];if(f.X.join(',')!==g.H.join(',')||f.ds.join(',')!==v.ds.join(','))throw Error('Class index');totals[run.method]=(totals[run.method]||0)+1;
   for(const s of run.solutions){if(!f.X.every((h,i)=>{const z=1n+BigInt(h)*BigInt(s),d=BigInt(f.ds[i]);return d*root(z/d)**2n===z;}))throw Error('Wrong solution');coeffs.add(s);}}
  const a=[...coeffs].map(BigInt).sort((x,y)=>x<y?-1:1),valid=[];
  for(let k=2;k<a.length;k++)for(let j=1;j<k;j++)for(let i=0;i<j;i++){tests++;const t=[a[i],a[j],a[k]];if(!g.H.every(h=>{const z=t.reduce((n,p)=>n*(1n+p*BigInt(h)),1n);return root(z)**2n===z;}))continue;
    const q=t.map(String);valid.push(q);allValid++;if(q.join(',')!==g.abc.join(','))newModels.set(q.join(','),q);}
  if(!valid.some(o=>o.join(',')===g.abc.join(',')))throw Error('Missing source model');
  result.push({abc:g.abc,H:g.H,positiveCoefficients:a.map(String),valid});}
 if(cursor!==runs.length)throw Error('Unconsumed row');
 return {groups:groups.length,totalClasses:groups.reduce((n,r)=>n+r.total,0),localExclusions:groups.reduce((n,r)=>n+r.eliminated.length,0),unboundedClasses:cursor,methods:totals,tests,allValid,newModels:[...newModels.values()].sort((a,b)=>a.join(',').localeCompare(b.join(','))),result};
}
const read=async p=>JSON.parse(await readFile(new URL(p,import.meta.url),'utf8'));
const original=await read('../prescribed-height-factors/frequent-million.json');
const sources=original.triples.map(r=>({abc:r.abc.map(String),marks:r.marks.map(q=>q[0]).sort((a,b)=>a-b).map(String)}));
const M=name=>({'complete-three-fibers.mjs':three,'nine-unrestricted-fibers.mjs':fields,'balanced-pell-orbits.mjs':balanced,'single-orbit-exponent-sieve.mjs':single}[name]);
const groups=tripleClasses(sources,M),fs=newFields(groups,M),cache=new Map();
const results=fs.map((r,i)=>{const k=r.X.join(',')+'/'+r.ds.join(',');if(!cache.has(k))cache.set(k,solveCharacterClass(r,M));return {i,...cache.get(k)};});
const result=censusTripleSpan(groups,fs,results,three.root),receipt=await read('./frequent-full-span.json');
assert.deepEqual({results,result},receipt);
const possible=new Set(result.result.flatMap(r=>r.valid.map(a=>a.join(','))));
assert.deepEqual([...possible].sort(),sources.map(t=>t.abc.join(',')).sort());
console.log(JSON.stringify({models:possible.size,heightSets:groups.length,unrestrictedClassRuns:results.length,replacementEdges:result.allValid-result.groups}));
