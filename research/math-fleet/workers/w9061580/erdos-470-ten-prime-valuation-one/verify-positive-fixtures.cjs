const {readFileSync}=require('node:fs');
const {join}=require('node:path');
const assert=require('node:assert/strict');
const rows=JSON.parse(readFileSync(join(__dirname,'positive-fixtures.json'),'utf8'));
for (const row of rows) {
  const ps=row.f.map(BigInt);
  assert.equal(new Set(ps).size,10);
  assert.equal(ps[0],3n);
  assert.equal(ps[1],BigInt(row.secondPrime));
  for(let i=0;i<ps.length;i++){
    const p=ps[i];assert(p>2n);if(i)assert(p>ps[i-1]);
    for(let d=2n;d*d<=p;d++)assert.notEqual(p%d,0n);
  }
  const n=ps.reduce((a,p)=>a*p,1n);
  const sigma=ps.reduce((a,p)=>a*(p+1n),1n);
  assert.equal(n,BigInt(row.n));assert.equal(sigma,BigInt(row.sigma));
  assert(n<10n**21n && sigma>2n*n);
  for(const p of ps)assert(sigma*p<2n*n*(p+1n));
  const ds=row.excessDivisors.map(BigInt);
  assert.equal(new Set(ds).size,4);
  for(const d of ds)assert(d>0n && d<n && n%d===0n);
  const excess=sigma-2n*n;
  assert.equal(excess,BigInt(row.e));assert.equal(ds.reduce((a,d)=>a+d,0n),excess);
}
console.log(JSON.stringify({examples:rows.length,maximalProperDivisors:30,chosenProperDivisors:12}));
