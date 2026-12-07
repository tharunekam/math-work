'use strict';
const fs = require('node:fs'), path=require('node:path'), assert=require('node:assert/strict');
const stockDir=path.join(__dirname,'stock');
const inputs={...require('./stock/stock-inputs.json'),'energy-dual-check.js':fs.readFileSync(path.join(stockDir,'energy-dual-check.js'),'utf8')};
const stock=require('./stock/loader')(inputs), checker=stock.get('./energy-dual-check');
const keys=['cycle','reverse','swap12','swap23'];
const packets=Object.fromEntries(keys.map(k=>[k,require('./'+k+'/reference.json')]));
const planes=require('./planes.cjs').makePlanes(stock,packets);
const threshold=stock.energy.find(row=>row.n===30).finalThreshold;
const factorial=k=>{let x=1n;for(let j=2;j<=k;j++)x*=BigInt(j);return x;};
function verify(packet) {
  const {root}=packet;
  assert(root.length>=2 && root.every(k=>Number.isInteger(k)&&k>0&&k<30) && new Set(root).size===root.length);
  const by=new Map(),anc=new Set();
  for(const w of packet.leaves) {
    assert.deepEqual(w.prefix.slice(0,root.length),root);const k=w.prefix.join(',');assert(!by.has(k));by.set(k,w);
    for(let j=root.length;j<w.prefix.length;j++)anc.add(w.prefix.slice(0,j).join(','));
  }
  let high=0,edges=0,visited=0,smallest=null,mass=0n;
  function walk(p) {
    const rest=Array.from({length:29},(_,i)=>i+1).filter(d=>!p.includes(d));
    const min=p.concat(rest).reduce((s,d,j)=>s+(d-1-j)**2,0);
    const key=p.join(','), w=by.get(key);
    if(min>=threshold)high++;
    else if(w) {
      let lower;
      if(w.reference) {
        const ref=packets[w.reference].ref, z=planes[w.reference];const weights=ref.weights.map(BigInt);
        rest.sort((a,b)=>weights[a]>weights[b]?-1:weights[a]<weights[b]?1:a-b);
        lower=p.concat(rest).reduce((v,d,j)=>v+z.cost[d][j+1],z.base);assert.equal(lower,w.lower);
      } else {const r=checker.check(w);edges+=r.dual_inequalities;lower=Number(r.lower_hundred_millionths);}
      assert(lower>0);smallest=smallest===null?lower:Math.min(lower,smallest);visited++;
    } else {assert(anc.has(key),'uncovered prefix '+key);for(const d of rest)walk(p.concat(d));return;}
    mass+=factorial(29-p.length);
  }
  walk(root);
  assert.equal(visited,packet.leaves.length);assert.equal(high,packet.high);assert.equal(edges,packet.edges);
  assert.equal(smallest,packet.smallest);assert.equal(mass,factorial(29-root.length));assert.equal(String(mass),packet.mass);
  assert.equal(threshold,packet.threshold);return {root,high,edges,minimum:smallest,strict:String(mass),leaves:visited};
}
module.exports={verify};
if(require.main===module) for(const file of process.argv.slice(2)) console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(file,'utf8')))));
