// Independent integer verification of the new full-divisor row.
const q=1039,L=1350697,a=1299,lo=L+2,hi=L+q+2;
const assert=(condition,msg)=>{if(!condition)throw Error(msg)};
let primeChecks=0,divisorChecks=0,anchorChecks=0,rowChecks=0;
for(const n of [q,L])for(let d=2;d*d<=n;d++){assert(n%d!==0,"prime");primeChecks++}
for(let x=1;x<=a;x++){assert(L%x!==0||x===1,"small divisor");divisorChecks++}
// General product theorem: for every possible a, the maximal product is below aL
// and the smallest b with a*b>L is greater than q.
for(let x=1;x<=a;x++){
  assert(x*q<L,"cut");
  assert(q*q<L,"divisor exclusion");
  const b0=Math.floor(L/x)+1;
  if(b0<=q*q){assert(b0>q && x*b0>L && x*(b0-1)<=L,"first product");
    assert(x*q*q<x*L,"cap");anchorChecks++}
}
let previous=0,first=0,last=0;
for(let b=Math.floor(L/a)+1;b<=q*q;b++){
  const g=a*b-L;
  assert(g>0 && (L+g)%a===0 && g<=a*q*q-L && g<=a*L-1-L,"row");
  assert(b>q && b<L,"factor obstruction");
  if(rowChecks===0)first=g;else assert(g-previous===a,"distinct gap");
  previous=g;last=g;rowChecks++;
}
assert(first===263&&last===1400947082&&rowChecks===1078482,"bounds");
assert(lo>1350685 && lo>780972,"disjoint old target ranges");
console.log(JSON.stringify({q,L,a,lo,hi,primeChecks,divisorChecks,anchorChecks,rowChecks,first,last,pairs:rowChecks*(hi-lo+1),oldVerifiedPairs:349821682,combinedConditionalPairs:rowChecks*(hi-lo+1)+349821682},null,2));
