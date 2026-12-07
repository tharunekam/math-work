'use strict';
const assert = require('node:assert/strict');
const {ghostSearch} = require('./ghosts.cjs');
const {quotientSearch} = require('./quotient.cjs');
const expected = require('./cutoffs.json');
function integerWitness(radix,budget,last,pair) {
  const [a,c] = pair.map(row => row.map(BigInt));
  assert.equal(a.length,last+1);
  assert.equal(c.length,last+1);
  assert.equal(a[0],1n); assert.equal(c[0],1n); assert.equal(a[1],1n);
  const parity=Array(last+1).fill(0), q=[1n], g=[0n], defects=[];
  parity[0]=1;
  for(let w=1;w<=9;w++)for(let i=w;i<=last;i++)parity[i]^=parity[i-w];
  for(let n=1;n<=last;n++){
    assert.equal(a[n]*a[n],1n);assert.equal(c[n]*c[n],BigInt(parity[n]));
    let u=n, place=1;
    while(u%radix===0){u/=radix;place*=radix;}
    const d=place*(u%radix);
    if(d<n && a[d]*a[n-d]!==a[n])defects.push(n);
    q[n]=c[n];for(let j=1;j<=n;j++)q[n]-=a[j]*q[n-j];
    g[n]=BigInt(n)*q[n];for(let j=1;j<n;j++)g[n]-=g[j]*q[n-j];
    if(n%2 && n%3 && n%5 && n%7)assert.equal(g[n],0n);
  }
  assert.ok(defects.length<=budget);return defects;
}
function run(){
  let cases=0,visits=0;const records=[];
  for(const [radix,...degrees] of expected)for(const [budget,last]of degrees.entries()){
    const first=ghostSearch(radix,last+1,budget),second=quotientSearch(radix,last+1,budget);
    assert.ok(first.complete && second.complete);assert.equal(first.last,last);assert.equal(second.last,last);
    assert.deepEqual(first.levels,second.levels);assert.equal(first.visits,second.visits);
    for(const result of [first,second])integerWitness(radix,budget,last,result.witness);
    records.push({radix,budget,last,visits:first.visits,counts:first.levels,witness:first.witness});
    visits+=first.visits;cases++;
  }
  assert.equal(cases,52);assert.equal(visits,51310823);return {cases,visitsPerMethod:visits,records};
}
module.exports={integerWitness,run};if(require.main===module)console.log(JSON.stringify(run()));
