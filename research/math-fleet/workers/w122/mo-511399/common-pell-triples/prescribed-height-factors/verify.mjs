import assert from 'node:assert/strict';
import {readFile} from 'node:fs/promises';
import {anyThreeCensus} from './kernel-box.mjs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const read=async file=>JSON.parse(await readFile(new URL(file,import.meta.url),'utf8'));
const mode=process.argv[2] || 'control';
if(mode==='control'){
  const heights=Array.from({length:12},(_,i)=>i+1), expected=[];
  for(let c=3;c<=100;c++) for(let b=2;b<c;b++) for(let a=1;a<b;a++){
    const marks=[];
    for(const x of heights){
      const z=(1+a*x)*(1+b*x)*(1+c*x), y=Math.floor(Math.sqrt(z));
      if(y*y===z) marks.push([x,String(y)]);
    }
    if(marks.length>=3) expected.push({abc:[a,b,c],marks});
  }
  assert.deepEqual(anyThreeCensus(heights,100,17).triples,expected);
  console.log('Direct control verified',expected.length);
}else if(mode==='small'){
  const target=await read('small-heights.json');
  assert.deepEqual(anyThreeCensus(target.heights,target.ceiling,8192),target);
  assert.equal(target.triples.length,18);
  console.log('Three-of-twelve coefficient models',target.triples.length);
}else if(mode==='large'){
  const targets=await read('ten-million.json'), inputs=await read('../all-five-twist-pools/twist-inputs.json');
  assert.equal(targets.length,11);
  for(const [i,row] of targets.entries()){
    assert.deepEqual(row.heights,inputs.shapes[i].marks.slice(0,3).map(Number));
    assert.deepEqual(anyThreeCensus(row.heights,row.ceiling,45000).triples,row.triples);
    console.log(row.heights.join(','),row.triples.length);
  }
}else if(mode==='fibers'){
  const cases=await read('whole-fibers.json');
  for(const row of cases){
    assert.deepEqual(genericCover(row.abc),row);
    for(const [sx,sy] of row.marks){
      const x=BigInt(sx), y=BigInt(sy);
      assert.equal(row.abc.reduce((z,k)=>z*(1n+BigInt(k)*x),1n),y*y);
    }
  }
  const primitive=new Map(cases.map(row=>[row.abc.join(','),row.marks.map(m=>BigInt(m[0]))]));
  const source=await read('../all-five-twist-pools/twist-inputs.json');
  for(const row of source.shapes)primitive.set(row.abc.join(','),row.marks.map(BigInt));
  const small=await read('small-heights.json'),primitiveKeys=new Set(),counts={};
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  for(const {abc} of small.triples){
    const g=abc.reduce(gcd),key=abc.map(a=>a/g).join(',');
    primitiveKeys.add(key);
    assert.ok(primitive.has(key));
    const marked=primitive.get(key).filter(x=>x%BigInt(g)===0n).length;
    counts[marked]=(counts[marked]||0)+1;
  }
  assert.equal(primitiveKeys.size,17);
  assert.deepEqual(counts,{3:11,4:5,5:2});
  const extra=new Set(),large=await read('ten-million.json');
  for(const row of large)for(const {abc} of row.triples) {
    assert.ok(primitive.has(abc.join(',')));
    if(!source.shapes.some(v=>v.abc.join(',')===abc.join(',')))extra.add(abc.join(','));
  }
  assert.deepEqual([...extra],['5,1457,30602']);
  console.log('Complete positive-input fibers',cases.length,counts);
}else throw Error('Expected control, small, large, or fibers');
