"use strict";

// Compare whole-word resource balances with the original forward product
// enumeration. All finite histories in this experiment are subsets of the
// same increasing list of early candidate primes.
function prime(n) {
  for (let d = 2; d*d <= n; d++) if (n % d === 0) return false;
  return n >= 2;
}
const initial = [13,19,31,43];
const index = new Map(initial.map((p,i)=>[p,i]));
const rows = [];
for (let p=47; rows.length < 21; p+=2) {
  if (!prime(p)) continue;
  let n=p+1,j=0;
  while (n % 2===0) n/=2;
  while (n % 3===0) { n/=3; j++; }
  if (j>2) continue;
  const required=[];
  for (const q of index.keys()) if (n%q===0) { n/=q; required.push(q); }
  if (n!==1) continue;
  let uses=0;
  for (const q of required) uses |= 1<<index.get(q);
  index.set(p,index.size);
  rows.push({p,j,uses});
}

const positions = new Map(rows.map((r,i)=>[r.p,i]));
const n=rows.length, end=rows[n-1].p;
const original = new Uint8Array(2**n);
let forwardCount=0;
function visit(chosen, floor, threes, support) {
  if (original[chosen]) throw new Error("Duplicate forward trace "+chosen);
  original[chosen]=1;
  forwardCount++;
  const size=support.length;
  for (let subset=0; subset<2**size; subset++) {
    let seed=1;
    const retained=[];
    for (let i=0;i<size;i++) {
      if (subset & (1<<i)) seed*=support[i];
      else retained.push(support[i]);
    }
    for (let j=0,base=2*seed;j<=threes;j++,base*=3) {
      for(let product=base;product<=end+1;product*=2) {
        const p=product-1, i=positions.get(p);
        if (p<=floor || i===undefined) continue;
        visit(chosen|(1<<i),p,threes-j,[...retained,p]);
      }
    }
  }
}
visit(0,43,2,initial);
let globalCount=0,mismatch=0,excessThrees=0,missingToken=0,twiceUsed=0;
for(let mask=0; mask<2**n; mask++) {
  let charges=0, needed=0, conflict=false;
  for(let bits=mask;bits;bits&=bits-1) {
    const i=31-Math.clz32(bits&-bits), row=rows[i];
    charges+=row.j;
    if (needed & row.uses) conflict=true;
    needed |=row.uses;
  }
  const allProduced=15|(mask<<4);
  if (charges>2) excessThrees++;
  if (needed & ~allProduced) missingToken++;
  if (conflict) twiceUsed++;
  const ok=charges<=2 && (needed & ~allProduced)===0 && !conflict;
  if (ok) globalCount++;
  if (Number(ok)!==original[mask]) mismatch++;
}
const summary={candidate_primes:rows.map(r=>r.p),subsets:2**n,forward_histories:forwardCount,
  global_feasible:globalCount,mismatches:mismatch,exceeding_three_budget:excessThrees,
  using_absent_token:missingToken,using_same_token_twice:twiceUsed,threshold:end};
console.log(JSON.stringify(summary,null,2));
if(mismatch) throw new Error("Resource and forward history classifications differ.");
