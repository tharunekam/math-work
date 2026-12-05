#!/usr/bin/env node
// Exhaust cyclic Sidon sets, then test the integer crop by literal distances and sums.
import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';
import { dirname,join } from 'node:path';
import { fileURLToPath } from 'node:url';

const limit=Number(process.argv[2]??30);
assert(Number.isInteger(limit)&&limit>=3&&limit<=45);
const stats={moduli:limit,rulers:0,cardinalities:0,lag_start_windows:0,sharp_endpoints:0,
             positive_differences_of_chosen_crops:0,max_cardinality:0};
const endpoint=(k,M,m)=>Math.floor(Math.max(0,2*(m-1)*M-k*(k-1))/(2*k))+1;
const hash=b=>createHash('sha256').update(b).digest('hex');

function test(M,A) {
  const k=A.length;
  if (!k) return;
  ++stats.rulers;
  stats.max_cardinality=Math.max(k,stats.max_cardinality);
  const double=A.concat(A.map(x=>x+M));
  const sums=new Set();
  for(let i=0;i<k;i++)for(let h=0;h<=i;h++) {
    const s=(A[i]+A[h])%M;
    assert(!sums.has(s));sums.add(s);
  }
  for(let m=1;m<=k;m++) {
    stats.cardinalities++;
    const j=m-1;
    const ds=A.map((_,i)=>double[i+j]-double[i]);
    stats.lag_start_windows+=k;
    assert.equal(ds.reduce((x,y)=>x+y,0),j*M);
    if(j>0) assert.equal(new Set(ds).size,k);
    const smallest=Math.min(...ds);
    if(j>0) assert(2*k*smallest+k*(k-1)<=2*j*M);
    const start=ds.indexOf(smallest),B=double.slice(start,start+m).map(x=>x-double[start]+1);
    assert.equal(B.length,m);assert.equal(B[0],1);
    assert.equal(B.at(-1),smallest+1);assert(B.at(-1)<=endpoint(k,M,m));
    if(B.at(-1)===endpoint(k,M,m))++stats.sharp_endpoints;
    const diffs=[];
    for(let i=0;i<m;i++)for(let h=0;h<i;h++)diffs.push(B[i]-B[h]);
    assert(diffs.every(x=>x>0));assert.equal(new Set(diffs).size,m*(m-1)/2);
    stats.positive_differences_of_chosen_crops+=diffs.length;
  }
}

for(let M=1;M<=limit;M++) {
  function grow(A,used,lo) {
    test(M,A);
    for(let x=lo;x<M;x++) {
      const next=new Set(used);
      let valid=true;
      for(const a of A) {
        const r=x-a,s=M-r;
        if(r===s||next.has(r)||next.has(s)){valid=false;break;}
        next.add(r);next.add(s);
      }
      if(valid) grow([...A,x],next,x+1);
    }
  }
  grow([],new Set(),0);
}
const prime=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true;};
const pp=new Set();
for(let p=2;p<=4096;p++)if(prime(p))for(let q=p;q<=4096;q*=p)pp.add(q);
const odds=[...pp].sort((a,b)=>a-b);
let exactFormulaCount=0, squarePairs=0;
for(const q of odds)for(let m=1;m<=q;m++) {
  const j=m-1;
  if(j>0) {
    const e=q%2?j*q-(q-1)/2:j*q-q/2+Number(2*j<=q);
    assert.equal(endpoint(q,q*q-1,m),e);++exactFormulaCount;
  }
}
for(let i=1;i<odds.length;i++) {
  const p=odds[i-1],q=odds[i];
  for(let n=p;n<=q;n++) {
    const right=2*n-q+1;
    if(n<q&&right>p+1) assert(endpoint(q,q*q-1,right)<=n*n);
    assert.equal(Math.max(p+1,right),n+1-Math.min(n-p,q-n));
    squarePairs++;
  }
}
const dir=dirname(fileURLToPath(import.meta.url));
console.log(JSON.stringify({...stats,proper_lag_bose_endpoints_through_4096:exactFormulaCount,
  bracketed_square_instances:squarePairs, tested_order_ceiling:4096,
  lean_source_sha256:hash(readFileSync(join(dir,'CyclicLagCrop.lean'))),
  verifier_sha256:hash(readFileSync(fileURLToPath(import.meta.url)))},null,2));
