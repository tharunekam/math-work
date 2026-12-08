import assert from 'node:assert/strict';
import { createHash } from 'node:crypto';
import { readFileSync } from 'node:fs';

const directory = new URL('.', import.meta.url);
const catalogueBlob = 'd44cfcbffc5e2fd41105da273f0536e35b4c4b82';
const cataloguePath = 'research/lefttosolve/Erdos687.erdos_687.parts.i/rank-maximizer-census/physical-starts.json';
const catalogueURL = 'https://raw.githubusercontent.com/tharunekam/math-work/9adbf4bfece3990cd1b3464dcc2078ed9df430db/' + cataloguePath;
const catalogueBytes = process.argv[2] ? readFileSync(process.argv[2]) : Buffer.from(await (async () => {
  const response = await fetch(catalogueURL);
  if (!response.ok) throw Error('Cannot read the frozen gap catalogue: ' + response.status);
  return response.arrayBuffer();
})());
const hash = createHash('sha1').update('blob ' + catalogueBytes.length + '\0').update(catalogueBytes).digest('hex');
assert.equal(hash, catalogueBlob);
const catalogue = JSON.parse(catalogueBytes);
const family = JSON.parse(readFileSync(new URL('four-large-prime-family.json', directory)));
const mod = (value,p) => (value%p+p)%p;
function join(congruence, p, residue) {
  const {value,period}=congruence;
  const a=mod(period,p);
  let inverse=1n;
  while (a*inverse%p!==1n) inverse++;
  return {value:value+period*mod((residue-value)*inverse,p),period:period*p};
}
function hulls(source, rows) {
  let best=null;
  for(const [index,cylinder] of source.cylinders.entries()) {
    const old = new Map(cylinder.fixed);
    for(const reflected of [false,true]) {
      let phase={value:0n,period:1n}, shared=[];
      for(const [p,r] of rows) {
        if(!old.has(p))continue;
        const newCovered=reflected?616-r:r;
        phase=join(phase,BigInt(p),BigInt(-newCovered-old.get(p)));
        shared.push(p);
      }
      const {value,period}=phase, width=BigInt(source.gap);
      // Least nonnegative relative start and its nearest negative representative.
      assert.ok(value>width && value-period < -616n);
      const distance=value-width;
      if(best===null || distance<BigInt(best.distance))best={
        distance:String(distance),startDifference:String(value),period:String(period),
        index,reflected,shared
      };
    }
  }
  return best;
}
function witness(source,best,rows) {
  const {fixed,holes}=source.cylinders[best.index];
  const old = new Map(fixed.map(([p,s])=>[p,BigInt(s)]));
  // All three exceed every prime in the concrete four-large example pack.
  holes.forEach((h,i)=>old.set([1009,1013,1019][i],-BigInt(h)));
  const d=BigInt(best.startDifference);
  const all=new Map(old);
  for(const [p,r] of rows) {
    const covered=best.reflected?616-r:r;
    const a=mod(-BigInt(covered)-d,BigInt(p));
    if(all.has(p))assert.equal(mod(all.get(p),BigInt(p)),a);
    all.set(p,a);
  }
  let phase={value:0n,period:1n};
  for(const [p,r] of all)phase=join(phase,BigInt(p),r);
  const a=phase.value,b=a+d;
  function verify(start,width,primes){
    for(let i=0;i<=width;i++){
      const point=start+BigInt(i);
      assert.equal(primes.every(p=>point%BigInt(p)!==0n),i===0||i===width);
    }
  }
  verify(a,source.gap,[...old.keys()]);
  verify(b,616,rows.map(([p])=>p));
  assert.equal(b-(a+BigInt(source.gap)),BigInt(best.distance));
  return {a:String(a),b:String(b),oldPrimes:[...old.keys()],newPrimes:rows.map(([p])=>p)};
}
const expected=JSON.parse(readFileSync(new URL('physical-gap-separation.json',directory)));
for(const [rank,source] of Object.entries(catalogue)) {
  const minimum=hulls(source,family.ordinary_rows);
  const example=witness(source,minimum,family.ordinary_rows);
  assert.deepEqual({minimum,example},expected.results[rank]);
  console.log(rank,minimum.distance);
}
