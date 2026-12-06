import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import * as three from '../../projective-grids/complete-three-fibers.mjs';
import {periodRanks} from '../../projective-grids/original-class-fields.mjs';
import {balancedOrbits} from '../../projective-grids/balanced-pell-orbits.mjs';
import {firstSieve} from '../../projective-grids/single-orbit-exponent-sieve.mjs';
function wideInitial(abc,fs,modules) {
 const a=abc.map(BigInt),pairs=[[0,1],[0,2],[1,2]],{powmod}=modules('complete-three-fibers.mjs');
 const gcd=(x,y)=>{while(y)[x,y]=[y,x%y];return x;},sf=(u,v)=>u*v/gcd(u,v)**2n;
 const expected=[...a,...pairs.map(([j,k])=>a[k]-a[j])];
 fs.forEach((row,i)=>{let n=1n;for(const [s,e]of row){const p=Number(s);if(!Number.isSafeInteger(p)||p<2)throw Error('factor bound');for(let j=2;j*j<=p;j++)if(p%j===0)throw Error('composite factor');n*=BigInt(p)**BigInt(e);}if(n!==expected[i])throw Error('factor product');});
 const support=a.map((v,i)=>{const ps=new Set(pairs.flatMap(([j,k],z)=>i===j||i===k?fs[3+z].map(t=>t[0]):[]));let ds=[1n];for(const s of ps){const p=BigInt(s);if(v%p)ds=ds.concat(ds.map(d=>d*p));}return ds.filter(d=>fs[i].every(([s])=>s==='2'||powmod(d%BigInt(s),(BigInt(s)-1n)/2n,BigInt(s))===1n));});
 const final=new Set(support[2].map(String)),raw=[];for(const x of support[0])for(const y of support[1]){const w=sf(x,y);if(final.has(String(w)))raw.push([x,y,w]);}
 const mods=[64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169,289,529,2809],gates=mods.map(m=>{const table=new Map(),A=a.map(k=>Number(k%BigInt(m)));function good(d){const key=Number(d%BigInt(m));if(!table.has(key)){const sq=new Uint8Array(m);for(let t=0;t<m;t++)sq[key*t*t%m]=1;table.set(key,sq);}return table.get(key);}return D=>{const Q=D.map(good);for(let x=0;x<m;x++)if(A.every((k,i)=>Q[i][(1+k*x)%m]))return true;return false;};});
 const local=raw.filter(D=>gates.every(fn=>fn(D)));
 const fsf=fs.slice(0,3).map(r=>r.reduce((k,[s,e])=>e%2?k*BigInt(s):k,1n));
 const survivors=[],forced=[];
 for(const D of local){let found;
  for(let i=0;i<3&&!found;i++){const [j,k]=pairs[i],other=3-j-k;for(const [s]of fs[3+i]){const p=BigInt(s);if(p===2n||a[j]%p===0n||powmod(D[j]*D[k]%p,(p-1n)/2n,p)!==p-1n)continue;const x=(p-powmod(a[j]%p,p-2n,p))%p;if(powmod(D[other]*((1n+a[other]*x)%p)%p,(p-1n)/2n,p)===p-1n){found=[s,j,k,other,String(x)];break;}}}
  const K=pairs.map(([j,k])=>String(sf(sf(fsf[j],fsf[k]),sf(D[j],D[k]))));(found?forced:survivors).push({ds:D.map(String),D:K,forced:found??null});
 }
 return {support:support.map(s=>s.length),initial:raw.length,local:local.length,survivors,forced};
}
const receipt=JSON.parse(await readFile(new URL('./second-wide-fiber.json',import.meta.url),'utf8'));
const calculated=wideInitial(receipt.abc,receipt.factorizations,()=>three);
const cache=new Map;
for(const row of calculated.survivors)row.per=periodRanks(row,200000,cache).map(v=>Number.isFinite(v)?v:1e12);
assert.deepEqual(calculated,receipt.local);
const marks=new Set;
for(const [i,f]of calculated.survivors.entries()){
 const row={...f,X:receipt.abc};let run;
 try{run=firstSieve(row,251,15,200000,balancedOrbits);}
 catch(error){if(!String(error).includes('has not reached'))throw error;run=firstSieve(row,65000,850,200000,balancedOrbits);}
 assert.deepEqual(run,receipt.runs[i]);for(const x of run.solutions)marks.add(x);
}
assert.deepEqual([...marks].map(BigInt).sort((a,b)=>a<b?-1:1).map(String),['1','703893960','23911673955']);
for(const x of marks){const n=receipt.abc.reduce((p,a)=>p*(1n+BigInt(a)*BigInt(x)),1n);assert.equal(three.root(n)**2n,n);}
console.log('All signed square classes completed', [...marks]);
