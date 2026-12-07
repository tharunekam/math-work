import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {tails, isFree, enumerateRightWords, opposite} from './search.mjs';

const read = name => JSON.parse(readFileSync(new URL(name, import.meta.url), 'utf8'));
const expected = read('result.json');
const expectedBoards = read('balanced40.json');
const catalogue = [];
for (let w = (1<<14)-1; w < 1<<23;) {
  if (isFree(BigInt(w), 23)) catalogue.push(w);
  const low = w & -w, next = w+low;
  w = next + Math.floor(((next^w)/low)/4);
}
assert.deepEqual(catalogue, tails);

const words = enumerateRightWords(), boards = [], groups = [];
for (let j=0; j<tails.length; j++) {
  let nodes=0, worst=0, allows20=0, decide20Nodes=0, balancedBoards=0;
  for (const right of words[j]) {
    const upper = opposite(right,21);
    assert.equal(upper.word,null,`unexpected 21-site completion of ${right}`);
    nodes += upper.nodes;
    worst = Math.max(worst,upper.nodes);
    const possible = opposite(right,20);
    decide20Nodes += possible.nodes;
    if (possible.word === null) continue;
    allows20++;
    const {all} = opposite(right,20,true);
    assert.equal(new Set(all).size,all.length);
    assert.ok(all.includes(possible.word));
    for (const left of all) {
      const word = (BigInt(right)<<45n) | BigInt(left);
      assert.equal(word.toString(2).replaceAll('0','').length,40);
      assert.ok(isFree(word,90));
      boards.push({right,left,board:word.toString()});
      balancedBoards++;
    }
  }
  groups.push({key:tails[j],count:words[j].length,nodes,worst,allows20,decide20Nodes,balancedBoards});
}
assert.deepEqual(groups,expected.groups);
assert.deepEqual(boards,expectedBoards);
console.log(JSON.stringify({rightWords:groups.reduce((s,x)=>s+x.count,0),
  opposite21:0,opposite20PositiveWords:groups.reduce((s,x)=>s+x.allows20,0),balanced40Boards:boards.length}));
