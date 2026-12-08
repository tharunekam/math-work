import assert from 'node:assert/strict';

// Physical positions 2h+1, h=0,...,304, are exposed by the parity reversal.
const oldRows = [[3,2],[5,4],[7,5],[11,0],[13,10]];
const holes = Array.from({length:305}, (_,h)=>h)
  .filter(h=>oldRows.every(([p,r])=>h%p!==r));
assert.equal(holes.length,119);
const primes = [];
for (let p=3;p<=305;p+=2) {
  if (primes.every(q=>p%q!==0)) primes.push(p);
}
const free = primes.filter(p=>oldRows.every(([q])=>q!==p));
let nodes=0, pruned=0;
function exclude(live, slots, index) {
  nodes++;
  const gains = free.slice(index).map(p=>{
    const hits=new Uint16Array(p);
    for (const h of live) hits[h%p]++;
    return Math.max(0,Math.max(...hits)-1);
  }).sort((a,b)=>b-a);
  const cap=slots+gains.slice(0,slots).reduce((sum,gain)=>sum+gain,0);
  if (live.length>cap) {pruned++;return;}
  assert.ok(index<11, 'A branch survived prime 59');
  const prime=free[index];
  for (let r=0;r<prime;r++) {
    const left=live.filter(h=>h%prime!==r);
    if (live.length-left.length>=2) exclude(left,slots-1,index+1);
  }
  exclude(live,slots,index+1);
}
exclude(holes,38,0);
assert.deepEqual([nodes,pruned],[6267,6044]);
console.log(JSON.stringify({oldRows,holes:holes.length,nodes,pruned}));
