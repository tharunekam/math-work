import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {outerMasks,enumerateBand} from './bands.mjs';
import {opposite,isFree} from './search.mjs';
const read = n => JSON.parse(readFileSync(new URL(n,import.meta.url),'utf8'));
const tails=outerMasks(14), expected=read('all-equality-result.json'), boards=[];
for(const ref of expected.roots) {
  const row={k:ref.k,goal:26-ref.k,words:0,positive:0,boards:0,nodes:0};
  enumerateBand(tails,row.k,(near,tail)=>{
    const right=near+tail*2**22, hit=opposite(right,row.goal);
    row.words++;row.nodes+=hit.nodes;
    if(hit.word===null)return;
    row.positive++;
    const {all}=opposite(right,row.goal,true);
    assert.equal(all.length,new Set(all).size);assert.ok(all.includes(hit.word));
    for(const left of all){
      const w=BigInt(left)|(BigInt(right)<<45n);
      assert.equal(w.toString(2).replaceAll('0','').length,40);assert.ok(isFree(w,90));
      boards.push(String(w));row.boards++;
    }
  });
  assert.deepEqual(row,ref);
}
boards.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
assert.deepEqual(boards,read('all-equality-words.json'));
assert.equal(new Set(boards).size,expected.total);
const reverse=word=>String(BigInt('0b'+BigInt(word).toString(2).padStart(90,'0').split('').reverse().join('')));
assert.equal(new Set([...boards,...boards.map(reverse)]).size,expected.confirmedEitherOrientation);
console.log(JSON.stringify(expected));
