const fs=require('node:fs');
const path=require('node:path');
const source=fs.readFileSync(path.join(__dirname,'verify-valuation-one.cjs'),'utf8');
const part=source.split('// The last endpoint is')[0];
const run=new Function(part+'return runOdd;')();
const saved=JSON.parse(fs.readFileSync(path.join(__dirname,'all-ten-prime-orders.json'),'utf8'));
const assert=require('node:assert/strict');
for(const row of saved.rows){
  const result=run(row.prefix,9,row.first,row.stop,4000000);
  assert.deepEqual(result,row);
}
const tail=[5,7,9,11,13,15,17,19,21].reduce((v,x)=>v*BigInt(x),3n**24n);
assert(tail>10n**21n);
console.log(JSON.stringify(saved.counts));
