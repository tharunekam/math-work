import {readFileSync} from 'node:fs';
import {deepStrictEqual} from 'node:assert';
import {makeHost} from './three-capacity-geometry.mjs';
import {burnside,replayGroupCategory} from './verify-all-three-size.mjs';

const masks=process.argv.slice(2).map(name=>/^[1-9][0-9]*$/.test(name)?Number(name):name);
if(!masks.length)throw Error('pass one or more registered physical support masks');
const results=[];
for(const mask of masks){
  const a=makeHost(mask);
  const packet=JSON.parse(readFileSync(new URL('three-size-supports/'+mask+'.json',import.meta.url)));
  if(packet.mask!==mask)throw Error('wrong physical support');
  const counts=burnside(a),maximum=Math.floor(a.length/3);
  deepStrictEqual(packet.classes.map(r=>r.minimum_group),Array.from({length:maximum},(_,i)=>i+1));
  const rows=packet.classes.map(({minimum_group,recipes})=>replayGroupCategory(mask,minimum_group,recipes));
  deepStrictEqual(rows.map(r=>r.representatives),counts.slice(1,maximum+1));
  results.push({mask,sites:a.length,labelled_partitions:(3**a.length-3*2**a.length+3)/6,
    representatives:rows.reduce((s,r)=>s+r.representatives,0),rows});
}
console.log(JSON.stringify(results,null,2));
