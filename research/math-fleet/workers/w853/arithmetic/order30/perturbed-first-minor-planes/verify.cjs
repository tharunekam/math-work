'use strict';
const assert = require('node:assert/strict');
const input = require('./stock/stock-inputs.json');
const stock = require('./stock/loader')(input);
const names = ['cycle','reverse','swap12','swap23'];
const packets = Object.fromEntries(names.map(id=>[id, require('./'+id+'/reference.json')]));
const full = process.argv.includes('--full-inputs');
const planes = require('./planes.cjs').makePlanes(stock, packets);
const receipt = require('./receipt.json');
for (const [id, packet] of Object.entries(packets)) {
  const r = packet.ref, w = r.weights.map(BigInt), plane=planes[id];
  if (full) {
    assert.deepEqual(require('./all-first-minors').allFirstMinors(30,r.inner),r);
    const minor = stock.get('./sparse-inner-minors').minorWithOmissions;
    assert.equal(String(minor(30,r.inner)),r.permanent);
    assert.equal(String(minor(30,r.inner,[0],[1])),packet.controls.minor);
  }
  const order=Array.from({length:29},(_,i)=>i+1).sort((a,b)=>(r.inner[a]??a)-(r.inner[b]??b));
  const nested=[];
  for(let length=2;length<=14;length++) {
    const prefix=order.slice(0,length);
    const rest=order.slice(length).sort((a,b)=>w[a]>w[b]?-1:w[a]<w[b]?1:a-b);
    const uniformLower=prefix.concat(rest).reduce((x,d,i)=>x+plane.cost[d][i+1],plane.base);
    nested.push({prefix,uniformLower});
  }
  assert.deepEqual({n:30,inner:r.inner,permanent:r.permanent,firstMinorOrbits:r.first.length,nested},receipt[id]);
  console.log(id, JSON.stringify(nested.find(r=>r.uniformLower>0)));
}
