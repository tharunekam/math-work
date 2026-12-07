import fs from 'node:fs';
import {confirmRootSymmetry} from './root-symmetry.mjs';
const read=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
const input={units:Buffer.from(read('units.hex').trim(),'hex'),roots:Buffer.from(read('roots.hex').trim(),'hex')};
const found=confirmRootSymmetry(input,1063),expected=JSON.parse(read('structural-root-replay.json'));
for(const [k,v] of Object.entries(found))if(expected[k]!==v)throw Error('root result mismatch: '+k);
console.log(JSON.stringify(found,null,2));
