import assert from "node:assert/strict";
import {createHash} from "node:crypto";

// The scalar and packed recurrences both index site zero immediately west of the wall.
function next(row, wall) {
  return (row >> 1n) ^ (row | (row << 1n) | BigInt(wall));
}
function trace(seed, word, ticks) {
  const out = [];
  let row = seed;
  for (let t=0; t<ticks; t++) {
    out.push(Number(row & 1n));
    row = next(row, word(t));
  }
  return out;
}
function siteTrace(seed, word, ticks) {
  let row = Array.from({length:ticks}, (_,j)=>Number((seed >> BigInt(j)) & 1n));
  const out = [];
  for (let t=0; t<ticks; t++) {
    out.push(row[0]);
    row = row.slice(1).map((left,j)=>left ^ (row[j] | (j ? row[j-1] : word(t))));
  }
  return out;
}
const zero = () => 0;
function build(p, ticks) {
  const drive = t=>Number(t%p < 2);
  let seed = 0n;
  for (let t=0; t<ticks; t++) {
    const active=drive(t), desired=active ? 1-drive(t+1) : 0;
    let value=seed;
    for (let j=0; j<t; j++) value=next(value, active ? drive(j) : 0);
    if (Number(value&1n)!==desired) seed |= 1n<<BigInt(t);
  }
  return seed;
}
function digest(s) {return createHash("sha256").update(s).digest("hex");}
const cases=[], H=192;
let physical=0, individual=0, triples=0, sampled=0, initial=0;
for (let p=3;p<=64;p++) {
  const D=t=>Number(t%p<2), seed=build(p,H), off=trace(seed,zero,H), driven=trace(seed,D,H);
  assert.equal(seed%(1n<<BigInt(p)),0n);
  assert.deepEqual(off,siteTrace(seed,zero,H));
  assert.deepEqual(driven,siteTrace(seed,D,H));
  physical+=H*(H-1);
  for (let t=0;t<H;t++) {
    if (D(t)) assert.notEqual(driven[t],D(t+1)); else assert.equal(off[t],0);
    if (t<p) assert.equal(off[t],0);
  }
  for (let q=1;q<=64;q++) for(let a=0;a<q;a++) {
    if(q%p!==0) for(let t=a;t+2*q<H;t+=q) {
      assert([t,t+q,t+2*q].some(i=>i%p>=2));
      assert([t,t+q,t+2*q].some(i=>off[i]===0));
      triples++;
    }
    if (q<2) continue;
    const pulse=t=>Number(t%q===a), bound=q<=p ? q : q%p ? 3*q : 0;
    if(!bound) continue;
    let n=seed, reached=false;
    for(let t=0;t<bound;t++) {
      sampled++;
      if(pulse(t)&&Number(n&1n)===pulse(t+1)) {reached=true;break;}
      n=next(n,pulse(t));
    }
    assert(reached);
    individual++;
  }
  initial+=p;
  cases.push({p,initialZeros:p,seedHex:seed.toString(16),offDigest:digest(off.join("")),adjacentDigest:digest(driven.join(""))});
}
const result={periods:[3,64],periodsTested:cases.length,horizon:H,scalarPhysicalCells:physical,verifiedInitialZeroBits:initial,
  triangularKernelTicks:cases.length*H*(H-1)/2,physicalSinglePulseTests:individual,singlePulseTicks:sampled,
  allSlidingThreeSampleAutonomousTests:triples,sha256:digest(JSON.stringify(cases)),examples:cases.filter(z=>[3,4,5,8,16,32,64].includes(z.p))};
console.log(JSON.stringify(result,null,2));
