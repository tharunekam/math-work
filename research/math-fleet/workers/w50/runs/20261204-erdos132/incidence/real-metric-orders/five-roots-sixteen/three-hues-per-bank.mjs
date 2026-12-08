import assert from 'node:assert/strict';
import { count, cosets, neighbors, edges } from './clebsch-digits.mjs';
import { image, orientations } from './clebsch-orientations.mjs';

function eligibleDoubles(C, lowBanks) {
  let allowed=C;
  for (const [bank, hues] of lowBanks) {
    for (let q=allowed; q; q&=q-1) {
      const i=31-Math.clz32(q&-q);
      if (count[C&neighbors[bank][i]] > (hues===1 ? 1 : 3)) allowed &= ~(1<<i);
    }
  }
  return allowed;
}

function passesObserverBounds(T, lowBanks) {
  for (const [bank,hues] of lowBanks) {
    if (hues!==2) continue;
    for (let q=T; q; q&=q-1) {
      const i=31-Math.clz32(q&-q);
      if (count[T&neighbors[bank][i]]>2) return false;
    }
  }
  return true;
}

function admissibleTiles(lowBanks,visit) {
  for (let C=1; C<65536; ++C) {
    const allowed=eligibleDoubles(C,lowBanks);
    for (let T=allowed; ; T=(T-1)&allowed) {
      if (passesObserverBounds(T,lowBanks)) visit(C,T,count[C]+count[T]);
      if (!T) break;
    }
  }
}

function maximumOtherBank(lowBanks) {
  let numerator=0,denominator=1,admissible=0,example=null;
  admissibleTiles(lowBanks,(C,T,s)=>{
    ++admissible;
    const e=edges[2], total=2*e[C]+2*e[T]-e[C^T];
    if (total*denominator>numerator*s) {
      numerator=total; denominator=s; example=[C,T];
    }
  });
  return {admissible,numerator,denominator,example};
}

const maxima=[[[0,1]],[[0,2]],[[0,2],[1,2]]].map(maximumOtherBank);
assert.deepEqual(maxima.map(x=>[x.admissible,x.numerator,x.denominator]),[
  [339201,48,16],[7376757,68,20],[3465003,46,16]
]);

const covered=new Set(), representatives=[];
let rich=0;
admissibleTiles([[0,2]],(C,T,s)=>{
  if (s*(s-1)/2-count[T]<=8*s) return;
  ++rich;
  if (covered.has(65536*C+T)) return;
  const before=covered.size;
  for (const scale of cosets[0]) for (let origin=0; origin<16; ++origin)
    for (const frob of [1,2,4,8]) covered.add(image(C,T,scale,origin,frob));
  const doubled=Array.from({length:16},(_,i)=>i).filter(i=>(T>>i)&1);
  const peak=Math.max(...doubled.map(i=>count[C&neighbors[0][i]]));
  assert.ok(peak>=2);
  const assignments=[1,6,7].map(v=>orientations(C,T,0,v));
  assert.deepEqual(assignments,[0,0,0]);
  representatives.push({C,T,orbit:covered.size-before,peak,assignments});
});
assert.deepEqual([rich,covered.size,representatives.length],[13460,13460,61]);
console.log(JSON.stringify({maxima,rich,representatives},null,2));
