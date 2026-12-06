import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {root,inv,mod,powmod} from '../../projective-grids/complete-three-fibers.mjs';
import {balancedOrbits} from '../../projective-grids/balanced-pell-orbits.mjs';
import {firstSieve} from '../../projective-grids/single-orbit-exponent-sieve.mjs';
const receipt=JSON.parse(await readFile(new URL('./wide-fiber.json',import.meta.url),'utf8'));
const a=receipt.abc.map(BigInt),pairs=[[0,1],[0,2],[1,2]];
const factors=[
 [],[[23,1],[127,1],[353,1],[937,1]],[[2,3],[3,3],[5,1],[7,1],[11,1],[19,1],[37,1],[157,1],[409,1],[15541,1]],
 [[2,4],[3,3],[5,1],[7,1],[11,1],[37,1],[157,1]],[[17,1],[23,1],[2364991,1],[63090719,1]],[[1951,1],[123791,1],[241560199,1]]
];
const values=[...a,...pairs.map(([i,j])=>a[j]-a[i])];
for(const [i,row]of factors.entries()){
 let n=1n;for(const [p,e]of row){assert.ok(Number.isSafeInteger(p)&&p>1);for(let j=2;j*j<=p;j++)assert.notEqual(p%j,0);n*=BigInt(p)**BigInt(e);}
 assert.equal(n,values[i]);
}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}
const sf=(u,v)=>u*v/gcd(u,v)**2n;
const kernel=row=>row.reduce((n,[p,e])=>e%2?n*BigInt(p):n,1n);
const support=a.map((value,i)=>{
 const primes=new Set(pairs.flatMap(([x,y],j)=>i===x||i===y?factors[3+j].map(([p])=>BigInt(p)):[]));
 let ds=[1n];for(const p of primes)if(value%p)ds=ds.concat(ds.map(v=>v*p));
 return ds.filter(d=>factors[i].every(([n])=>n===2||powmod(d%BigInt(n),BigInt(n-1)/2n,BigInt(n))===1n));
});
const third=new Set(support[2].map(String)),classes=[];
for(const s of support[0])for(const t of support[1]){const u=sf(s,t);if(third.has(String(u)))classes.push([s,t,u]);}
assert.equal(classes.length,16);
function allowed(ds,M){
 const m=BigInt(M),table=ds.map(d=>{const set=new Set();for(let y=0n;y<m;y++)set.add(Number(d*y*y%m));return set;});
 for(let x=0n;x<m;x++)if(a.every((v,i)=>table[i].has(Number((1n+v*x)%m))))return true;
 return false;
}
const remaining=classes.filter(ds=>[64,81,25,49,11,13,17,19,23,29,31,37,41,43,47,53,59,61,125,169,289,529,2809].every(m=>allowed(ds,m)));
const sorted=rows=>rows.map(v=>v.join(',')).sort();
assert.deepEqual(sorted(remaining),sorted(receipt.classes));
const K=factors.slice(0,3).map(kernel),all=new Set();
for(const [i,strings]of receipt.classes.entries()){
 const ds=strings.map(BigInt),D=pairs.map(([j,k])=>String(sf(sf(K[j],K[k]),sf(ds[j],ds[k]))));
 assert.deepEqual(D,receipt.fields[i]);
 if(receipt.forced[i]){
  const [sp,j,k,l,sx]=receipt.forced[i],p=BigInt(sp),x=BigInt(sx);
  assert.equal(sp,'1951');assert.equal(a[j]%p,a[k]%p);assert.notEqual(a[j]%p,0n);
  assert.equal(powmod(ds[j]*ds[k]%p,(p-1n)/2n,p),p-1n);
  assert.equal(x,mod(-inv(a[j]%p,p),p));assert.equal(powmod(ds[l]*((1n+a[l]*x)%p)%p,(p-1n)/2n,p),p-1n);
  continue;
 }
 const row={X:receipt.abc,ds:strings,D,per:i===0?[5556,2,2]:[5556,Infinity,Infinity]};
 let result;try{result=firstSieve(row,251,15,100000,balancedOrbits);}catch{result=firstSieve(row,65000,850,200000,balancedOrbits);}
 assert.deepEqual(result,receipt.runs[i]);for(const x of result.solutions)all.add(x);
}
assert.deepEqual([...all].map(BigInt).sort((x,y)=>x<y?-1:1).map(String),['1','20720703','703893960']);
for(const s of all){const x=BigInt(s),n=a.reduce((v,k)=>v*(1n+x*k),1n);assert.equal(root(n)**2n,n);}
console.log('All 8 square classes verified', [...all]);
