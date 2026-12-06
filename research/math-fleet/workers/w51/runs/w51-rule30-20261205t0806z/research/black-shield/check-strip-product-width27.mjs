import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {symbolicStrip} from './binary-strip.mjs';
import {productRecords,verifyProduct} from './strip-product.mjs';

const expected=JSON.parse(await readFile(new URL('./strip-product-width27.json',import.meta.url),'utf8'));
const {width}=expected;
const diagram=symbolicStrip(width);
const transitions=[];
let root=diagram.all, explicit=0n;
while(true) {
  const next=diagram.step(root,1);
  transitions.push([root,next,1]);
  explicit+=2n*diagram.count(root);
  if(root===next)break;
  root=next;
}
const nodeCount=diagram.nodes();
assert.ok(Number.isSafeInteger(4*nodeCount*nodeCount));
const unique=Array.from({length:width},()=>new Set());
let peak=0,checked=0;
for(const edge of transitions) {
  const proof=productRecords(diagram,width,[edge]);
  verifyProduct(diagram,width,[edge],proof);
  peak=Math.max(peak,proof.intern);
  checked+=proof.intern;
  for(const [depth,records] of proof.levels.entries()) {
    for(const row of records) unique[depth].add(4*(row.a*nodeCount+row.b)+2*row.l+row.c);
  }
}
const actual={width,images:transitions.length,diagram_nodes:nodeCount,explicit:String(explicit),
  peak_local_facts:peak,individually_checked_facts:checked,
  shared_facts:unique.reduce((n,x)=>n+x.size,0),depths:unique.map(s=>s.size)};
assert.deepEqual(actual,expected);
console.log(JSON.stringify(actual));
