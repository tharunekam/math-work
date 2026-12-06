/** Reconstruct the complete initial classes from the full deletion and projection censuses. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {physicalWords} from '../census/physical_words.mjs';
import {numericTriple} from './prefix_maxima.mjs';

const input = path => JSON.parse(readFileSync(new URL(path,import.meta.url)));
const certified = input('../forest/deletion-transfer.json').complete;
const trees = new Set(input('./front-deletion-trees.json').input.map(r=>r.word));
const seeds = input('./pruned-projections.json')['21'];
const classes = new Map(certified.map(r=>[r.key,{key:r.key,count:r.physical,words:[]}]));
const ban = numericTriple();
let physical=0;
physicalWords(21,word => {
  physical++;
  const row=classes.get(word%4096);
  if(!row) return;
  const mask=4194303 ^ ban(word);
  const seed=seeds.find(r=>(mask&r.early)===mask);
  if(!seed) assert.ok(trees.has(word));
  row.words.push([word,seed?.early??null]);
});
const result=[...classes.values()];
assert.equal(result.length,114);
assert.equal(result.reduce((sum,r)=>sum+r.words.length,0),480);
assert.equal(physical,8281508);
assert.equal(trees.size,68);
assert.deepEqual(result,input('./closed-front21.json'));
console.log(JSON.stringify({population:21,physical,closed_classes:114,closed_words:480,transferred_trees:68}));
