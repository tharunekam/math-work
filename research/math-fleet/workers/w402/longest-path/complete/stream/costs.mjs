import {readFileSync} from 'node:fs';
import {compareSearches} from './compare.mjs';
import {unpackWire} from '../direct/packed/wire.mjs';
import {expandBank} from '../direct/packed/permutations.mjs';
const expected=JSON.parse(readFileSync(new URL('./costs.json',import.meta.url)));
for(const goal of expected.orders){
  const n=goal.order,tag=String(n).padStart(2,'0');
  const data=JSON.parse(readFileSync(new URL('../direct/packed/order'+tag+'.json',import.meta.url)));
  const proof=compareSearches(n,unpackWire(Buffer.from(data.wire,'base64')),expandBank(n,Buffer.from(data.bank,'base64')));
  for(const field of Object.keys(goal))if(proof[field]!==goal[field])throw Error('Numerical disagreement '+n+'/'+field);
  console.log(JSON.stringify(proof));
}
