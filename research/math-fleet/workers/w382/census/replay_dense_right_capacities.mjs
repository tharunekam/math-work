/** Check the exact right capacities for all dense 45-site halves and classify the 23+17 boards. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {maskCapacities} from './catalogue_search.mjs';
import {makeRightSearch} from './right_continuation.mjs';
import {numericTriple} from '../boundary/prefix_maxima.mjs';

function allContinuations(left, wanted) {
  const power = Array.from({length:91}, (_,j)=>1n << BigInt(j));
  const future = Array.from({length:46}, (_,p)=>(power[90]-power[45+p]));
  const triggered = Array.from({length:45},()=>[]);
  const full = BigInt(left);
  let firstBan = 0n;
  for(let d=1; 3*d<90; d++) for(let a=0; a+3*d<90; a++) {
    const third = a+2*d, last = a+3*d;
    if(last<45) continue;
    const before = power[a] | power[a+d];
    if(third<45) {
      const need = before | power[third];
      if ((full & need) === need) firstBan |= power[last];
    } else {
      triggered[third-45].push([before,power[last]]);
    }
  }
  const words=[];
  let nodes=0;
  function visit(position, chosen, banned, needed) {
    nodes++;
    if (!needed) {words.push(Number(chosen >> 45n)); return;}
    const available = future[position] & ~banned;
    let rest=available;
    for(let i=0;i<needed;i++) {
      if(!rest)return;
      rest &= rest-1n;
    }
    let site=position;
    while(!(available & power[45+site]))site++;
    visit(site+1,chosen,banned,needed);
    let next=banned;
    for(const [both,last] of triggered[site])if((chosen & both)===both)next |= last;
    visit(site+1,chosen|power[45+site],next,needed-1);
  }
  visit(0,full,firstBan,wanted);
  return {words:words.sort((a,b)=>a-b),nodes};
}

const read = name => readFileSync(new URL(name, import.meta.url), 'utf8');
const table = name => read(name).trimEnd().split('\n').map(line => line.split('\t').map(Number));
const caps = JSON.parse(read('maxima-through-45.json')).caps;
const check = makeRightSearch(caps, maskCapacities(20), numericTriple());
const rows = table('dense-right-capacities.tsv');
const halves = [...table('dense23.tsv'), ...table('dense24.tsv')].map(row => row[0]);
assert.deepEqual(rows.map(row => row[0]), halves);
const contacts = [], histogram = new Map();
for (const [left, capacity, witness, nodes] of rows) {
  const board = BigInt(left) | (BigInt(witness) << 45n);
  assert.equal(witness.toString(2).replaceAll('0','').length, capacity);
  for (let d=1n; 3n*d<90n; d++) {
    assert.equal(board & (board >> d) & (board >> (2n*d)) & (board >> (3n*d)), 0n);
  }
  const upper = check(left, Infinity, capacity+1);
  assert.deepEqual([upper.witness,upper.nodes,upper.limited], [null,nodes,false]);
  const pop = left.toString(2).replaceAll('0','').length;
  const key = pop+'+'+capacity;
  histogram.set(key, (histogram.get(key) ?? 0) + 1);
  if (pop === 23 && capacity === 17) {
    for (const right of allContinuations(left,17).words) contacts.push([left,right]);
  }
}
assert.deepEqual(contacts,table('dense-23-17.tsv'));
assert.deepEqual(Object.fromEntries(histogram), {'23+14':396,'23+15':1905,'23+16':582,
  '23+17':9,'24+14':1,'24+15':1});
assert.equal(contacts.length,17);
console.log(JSON.stringify({dense_halves:rows.length,histogram:Object.fromEntries(histogram),
  oriented_23_17:contacts.length,reflections:contacts.length}));
