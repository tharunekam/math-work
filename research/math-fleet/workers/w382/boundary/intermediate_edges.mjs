import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';
import {physicalWords} from '../census/physical_words.mjs';
import {edgeCover} from './edge_cover.mjs';
import {exactCap23} from './raw_split.mjs';
import {coreSolver} from './positive_suffix.mjs';

export function replay(demand) {
  assert([20,21,22].includes(demand));
  const counts=new Uint32Array(4096);
  physicalWords(22,w=>counts[Math.floor(w/2**33)]++);
  const record=JSON.parse(readFileSync(new URL('edge/p22-right'+demand+'-d12.json',import.meta.url)));
  const result=edgeCover(22,12,counts,coreSolver(41-demand,exactCap23()));
  result.right_demand=demand;
  assert.deepEqual(result,record);
  return {right_demand:demand,excluded_left:result.covered,remaining_left:result.live};
}
if(process.argv[1]===fileURLToPath(import.meta.url)) console.log(JSON.stringify(replay(Number(process.argv[2]))));
