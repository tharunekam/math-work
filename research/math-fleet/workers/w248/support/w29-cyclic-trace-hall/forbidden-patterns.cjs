'use strict';
/*
Exact two-pattern characterization of the cyclic Hall condition, for primes p>=7.
This is independent W248 support, not a proof of unrestricted MO515077.

For D subset F_p, the previous cyclic Hall criterion for every nonzero step
is equivalent to avoiding both affine patterns {a,a+d,a+2d} and
{a,a+d,a+3d,a+4d}, d!=0.

Necessity: in the cycle with step d, the three sources have at most five
targets, and the four sources have at most seven. Both violate two-copy Hall.

Sufficiency: fix a step and order D cyclically. For two or more sources,
write the positive consecutive cyclic gaps g (their sum is p). The absence
of the two patterns implies no adjacent gaps 1,1 or 2,2, and no 1,2,1.
For the 2,2 prohibition use the same three-point pattern with step 2d.
Consequently any two successive gaps equal to 1 must be separated by
a gap >=3: if all intervening gaps were 2, zero, one, or at least two
intervening gaps would violate 1,1, 1,2,1, or 2,2, respectively.
For a proper cyclically consecutive block of k sources, each gap 1
contributes +1 to sum(2-g), each gap 2 contributes 0, and each >=3
contributes <=-1. Between every two positive contributions there is a
negative one. Hence the sum <=1, giving 2k <= span+3.
For the whole cycle, the same charging is cyclic: if there are at least
two gaps 1, charge each to a distinct gap >=3 following it. If there is
exactly one gap 1 and no gap >=3, all other gaps are 2, so either there
are adjacent 2s or p<=3. Both are impossible. If there are no gaps 1,
all gaps already >=2. Thus 2|D|<=p in every case. Empty and singleton D
are immediate. The two inequalities imply the full cyclic Hall condition
of the previous proof, so every subset has the required two-copy matching.

For a nonsplit trace region in determinant delta, the earlier column
identification then gives an exact forbidden-pattern test, with no interval
enumeration required. Scaling t by u maps delta to u^2 delta, so the two
square classes tested below exhaust the determinant types at each prime.

The optimum search below enumerates all feasible sorted prefixes; its
cardinality upper bound is the current size plus all remaining candidates.
The incremental test covers a new point at an end or midpoint of a
three-term AP, or at an outer or inner point of the four-point pattern
(the remaining placements are reversals). It is therefore exact, not a
heuristic. A separate full interval scan checks every optimal witness.
Independent direct full interval and two-pattern tests agreed on all
665728 subsets at primes 7,11,13,17,19. Exact optimum computations finished
for both determinant classes at every prime 7..73. At p=73 both maxima are
13 traces, or 68328 determinant-delta matrices. The stdout JSONL of the
successful Node v22.16.0 run has SHA256
abe2252f00bd83d8b7780fd96f8e4d760461da6ae56a1ec5518925e750df675e.
This is mathematical and finite computational evidence, not a Lean verdict.
*/
// Exact check of the two-pattern criterion, and optimal small nonsplit regions.
const assert = require('node:assert/strict');
const mod = (x,p) => (x%p+p)%p;
function patternFree(D,p) {
  const S = new Set(D);
  for (const a of D) for (const b of D) if (a!==b) {
    const d=mod(b-a,p);
    if(S.has(mod(a+2*d,p))) return false;
    if(S.has(mod(a+3*d,p)) && S.has(mod(a+4*d,p))) return false;
  }
  return true;
}
function fullHall(D,p) {
  const m=D.length;
  for(let c=1;c<p;c++){
    const v=D.map(x=>x*c%p).sort((a,b)=>a-b);
    for(let i=0;i<m;i++)for(let k=1;k<=m;k++){
      const j=i+k-1, span=v[j%m]+(j>=m?p:0)-v[i];
      if(2*k>Math.min(p,span+3))return false;
    }
  }
  return true;
}
for(const p of [7,11,13,17,19]){
  let valid=0;
  for(let mask=0;mask<2**p;mask++){
    const D=[];for(let i=0;i<p;i++)if(mask&(1<<i))D.push(i);
    const b=patternFree(D,p);assert.equal(b,fullHall(D,p),JSON.stringify({p,D}));
    valid+=Number(b);
  }
  console.log(JSON.stringify({p,allSubsets:2**p,valid}));
}
function optimum(p,delta){
  const sq=new Set(Array.from({length:p},(_,x)=>x*x%p));
  const C=Array.from({length:p},(_,x)=>x).filter(x=>!sq.has(mod(x*x-4*delta,p)));
  let best=[],nodes=0;
  const present=new Uint8Array(p);
  function canAdd(D,x){
    for(const a of D){
      const d=mod(a-x,p);
      if(present[mod(x+2*d,p)] || present[mod(x-d,p)])return false;
      if(present[mod(x+3*d,p)] && present[mod(x+4*d,p)])return false;
      if(present[mod(x-2*d,p)] && present[mod(x-3*d,p)])return false;
    }
    return true;
  }
  function visit(D,i){
    nodes++;
    if(D.length>best.length)best=D.slice();
    if(D.length+C.length-i<=best.length)return;
    for(let j=i;j<C.length;j++){
      if(D.length+C.length-j<=best.length)break;
      const x=C[j];if(!canAdd(D,x))continue;
      D.push(x);present[x]=1;visit(D,j+1);present[x]=0;D.pop();
    }
  }
  visit([],0);assert(fullHall(best,p));
  return {p,delta,candidates:C.length,optimum:best.length,witness:best,nodes,matrices:p*(p-1)*best.length};
}
for(const p of [7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]){
  const sq=new Set(Array.from({length:p},(_,x)=>x*x%p));
  const nonsq=Array.from({length:p-1},(_,x)=>x+1).find(x=>!sq.has(x));
  for(const delta of [1,nonsq])console.log(JSON.stringify(optimum(p,delta)));
}
