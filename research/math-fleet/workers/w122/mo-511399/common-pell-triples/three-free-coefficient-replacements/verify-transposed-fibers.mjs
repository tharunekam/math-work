import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';

function triplesOfInputs(row) {
  const xs=row.marks.map(([x])=>BigInt(x));
  for(let i=0;i<xs.length;i++) assert(xs[i]>0n && (!i || xs[i]>xs[i-1]));
  const triples=[];
  for(let i=0;i<xs.length;i++) for(let j=i+1;j<xs.length;j++) for(let k=j+1;k<xs.length;k++)
    triples.push([xs[i],xs[j],xs[k]].join('/'));
  return triples;
}
function verify(modelData,orbitData,cover=genericCover) {
  const seeds=[...modelData.records,modelData.additional];
  assert.equal(seeds.length,413);
  const rows=new Map(orbitData.records.map(r=>[r.abc.join('/'),r]));
  assert.equal(rows.size,orbitData.records.length);
  let frontier=[...new Set(seeds.flatMap(triplesOfInputs))];
  const seen=new Set(frontier),stages=[],hist=Array(6).fill(0);
  let classes=0,marks=0;
  while(frontier.length) {
    stages.push(frontier.length);
    const next=[];
    for(const key of frontier) {
      const abc=key.split('/').map(x=>{const a=Number(x);assert(Number.isSafeInteger(a)&&BigInt(a)===BigInt(x));return a;});
      const actual=cover(abc),expected=rows.get(key);
      assert.deepEqual(actual,expected,key);
      for(const [x,y] of actual.marks){
        const X=BigInt(x),Y=BigInt(y);
        assert(X>0n&&Y>0n&&Y*Y===abc.reduce((p,k)=>p*(1n+BigInt(k)*X),1n));
      }
      const m=actual.marks.length;
      assert(m<hist.length);hist[m]++;classes+=actual.classes.length;marks+=m;
      for(const k of triplesOfInputs(actual)) if(!seen.has(k)){seen.add(k);next.push(k);}
    }
    frontier=next;
  }
  assert.equal(seen.size,rows.size);
  assert.deepEqual(stages,[583,48]);assert.deepEqual(hist,[341,191,41,36,16,6]);
  assert.equal(classes,1452);assert.equal(marks,475);
  assert.deepEqual([stages,hist,classes,marks],[orbitData.stages,orbitData.hist,orbitData.classes,orbitData.marks]);
  return {stages,hist,classes,marks};
}
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
console.log(JSON.stringify(verify(read('./two-anchor-complete-fibers.json'),read('./transposed-fibers.json'))));
