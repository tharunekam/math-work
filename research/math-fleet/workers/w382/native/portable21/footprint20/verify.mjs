import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {decodeFootprint} from './codec.mjs';
import {independentlyPossible} from './right-tail-lookup.mjs';
const file=n=>readFileSync(new URL(n,import.meta.url),'utf8');
const meta=JSON.parse(file('result.json')),raw=Buffer.from(file('decision.b64'),'base64');
assert.equal(raw.length,meta.bytes);
assert.equal(createHash('sha256').update(raw).digest('hex'),meta.sha256);
const {levels,no,yes,accepts}=decodeFootprint(raw);
assert.deepEqual(levels.map(x=>x.length),meta.layers);
assert.equal(no.length,meta.maximal_impossible);assert.equal(yes.length,meta.minimal_feasible);
const N=1<<22,up=new Uint8Array(N),down=new Uint8Array(N);
for(const [m,value] of yes){
  const w=BigInt(value);assert.equal(Number(w&4194303n),m);
  let weight=0;for(let z=w;z;z&=z-1n)weight++;assert.equal(weight,20);
  for(let d=1n;3n*d<45n;d++)assert.equal(w&(w>>d)&(w>>(2n*d))&(w>>(3n*d)),0n);
  up[m]=1;
}
const independent=independentlyPossible(no,20);
for(const q of no){assert.equal(independent.lookup[q],0);down[q]=1;}
for(let bit=1;bit<N;bit*=2)for(let base=0;base<N;base+=2*bit){
  for(let i=base;i<base+bit;i++){up[i+bit]|=up[i];down[i]|=down[i+bit];}
}
let total=0;
for(let m=0;m<N;m++){assert.equal(up[m]+down[m],1);assert.equal(accepts(m),Boolean(up[m]));total+=up[m];}
assert.equal(total,meta.reachable);
console.log(JSON.stringify({checked_all:N,reachable:total,impossible:N-total,positive:yes.length,negative:no.length,bytes:raw.length}));
