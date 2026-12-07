'use strict';
// Node >=18, no dependencies, no network. The finite profiles exercise the
// minor/cut inequalities independently of the analytic asymptotic argument.
const assert = require('node:assert/strict');
const rows = [];
function permutations(xs) {
  if (!xs.length) return [[]];
  return xs.flatMap((x,i) => permutations(xs.filter((_,j)=>j!==i)).map(q=>[x,...q]));
}
function minorTable(n, bands) {
  const limit=1<<n;
  const sets=Array.from({length:limit},(_,mask)=>Array.from({length:n},(_,i)=>i).filter(i=>mask>>i&1));
  const pm=Array.from({length:limit},()=>Array(limit).fill(0n));
  pm[0][0]=1n;
  for(let r=1;r<limit;r++){
    const i=sets[r][0], previous=r^(1<<i);
    for(let c=1;c<limit;c++) if(sets[r].length===sets[c].length)
      pm[r][c]=sets[c].reduce((t,j)=>t+bands[Math.abs(i-j)]*pm[previous][c^(1<<j)],0n);
  }
  return {pm,sets,limit};
}
function W(m){
  let w=0n;
  for(let k=1;k<=m;k++) w+=BigInt((k>>1)*((m+1-k)>>1));
  return w;
}
for(let n=3;n<=7;n++){
  const id=Array.from({length:n-1},(_,i)=>i+1);
  const perm=permutations(id);
  const profiles=[];
  const push=(nums,den)=>profiles.push({a:[0n,...nums.map(BigInt)],den:BigInt(den)});
  const indices=n<=6?perm.map((_,i)=>i):[0,1,2,7,13,67,134,181,240,479,718,719];
  for(const t of indices){
    push(perm[t],1);
    const q=perm[(41*t+5)%perm.length];
    push(id.map((d,i)=>3*d+2*perm[t][i]+q[i]),6);
  }
  const pNat=minorTable(n,[0n,...id.map(BigInt)]).pm[(1<<n)-1][(1<<n)-1];
  let inequalities=0, nonnatural=0;
  for(const {a,den} of profiles){
    const {pm,sets,limit}=minorTable(n,a);
    let p=0n,pMax=0n,E=0n,squares=0n;
    for(let d=1;d<n;d++){
      const delta=a[d]-BigInt(d)*den;
      squares+=delta*delta;
      p+=delta;
      assert(p>=0n);
      if(p>pMax)pMax=p;
      E+=2n*p;
    }
    assert.equal(p,0n);
    assert(squares<=E*den);
    assert(pMax**3n<=8n*E**2n*den);
    if(E>0n){
      nonnatural++;
      assert(pm[limit-1][limit-1]>pNat*den**BigInt(n));
    }
    for(let r=1;r<limit;r++) for(let c=1;c<limit;c++){
      const s=sets[r].length;
      if(s!==sets[c].length)continue;
      const w=W(s-1);
      assert(24n*w>=BigInt((s-1)*(s-2)*(s-3)));
      for(const i of sets[r])for(const j of sets[c]){
        const q=pm[r^(1<<i)][c^(1<<j)];
        assert(BigInt(n-1)*pm[r][c]>=(BigInt(n-1)*a[Math.abs(i-j)]+den*w)*q);
        inequalities++;
      }
    }
  }
  rows.push({n,profiles:profiles.length,nonnatural,minorInequalities:inequalities});
}
const constants={
  thresholdExponent:60,
  energyCut:68,
  gradientError:170000000,
  allProfileStabilityDenominator:4096
};
assert(9*3*25001+18*(3*(648+24+9*17)+25001*350)<constants.gradientError);
assert(5*(10**10-constants.gradientError)>4*10**10);
assert(68*(3*64-1)*19>60*4096);
console.log(JSON.stringify({rows,constants},null,2));
