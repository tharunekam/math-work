'use strict';
const fs=require('node:fs'),path=require('node:path'),assert=require('node:assert/strict');
function join(rows) {
  const roots=new Map(rows.map(r=>[r.root.join(','),r])),ancestors=new Set();
  assert.equal(roots.size,rows.length);
  for(const r of rows) {
    assert.deepEqual(r.root.slice(0,2),[3,2]);
    for(let j=2;j<r.root.length;j++)ancestors.add(r.root.slice(0,j).join(','));
  }
  const factorial=k=>{let x=1n;for(let i=2;i<=k;i++)x*=BigInt(i);return x;};
  const seen=new Set();
  function walk(p) {
    const k=p.join(','),r=roots.get(k);
    if(r){assert(!seen.has(k));seen.add(k);assert.equal(BigInt(r.strict),factorial(29-p.length));return BigInt(r.strict);}
    assert(ancestors.has(k),'missing prefix '+k);
    let sum=0n;for(let j=1;j<30;j++)if(!p.includes(j))sum+=walk(p.concat(j));return sum;
  }
  const strict=walk([3,2]);assert.equal(strict,factorial(27));assert.equal(seen.size,rows.length);
  return {root:[3,2],sectors:rows.length,strict:String(strict),dualOrGibbsLeaves:rows.reduce((s,r)=>s+r.leaves,0),
    energyLeaves:rows.reduce((s,r)=>s+r.high,0),verifiedDualEdges:rows.reduce((s,r)=>s+r.edges,0),
    smallestHundredMillionths:Math.min(...rows.filter(r=>r.minimum!==null).map(r=>r.minimum))};
}
module.exports={join};
if(require.main===module) {
  const rows=require('./pair-3-2-ledger.json'),verify=require('./verify-subtree.cjs').verify;
  for(const {folder,name,sha,...expected} of rows){
    const source=fs.readFileSync(path.join(__dirname,'subtrees',folder,name));
    const digest=require('node:crypto').createHash('sha1').update('blob '+source.length+'\0').update(source).digest('hex');
    assert.equal(digest,sha);
    assert.deepEqual(verify(JSON.parse(source)),expected);
  }
  console.log(JSON.stringify(join(rows)));
}
