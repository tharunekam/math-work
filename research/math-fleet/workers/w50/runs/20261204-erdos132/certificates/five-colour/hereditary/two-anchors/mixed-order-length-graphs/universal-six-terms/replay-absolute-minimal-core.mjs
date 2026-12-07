import fs from 'node:fs';
import {complete} from './absolute-minimal-core.mjs';
const r=complete();if(JSON.stringify(r)!==JSON.stringify(JSON.parse(fs.readFileSync(new URL('./absolute-minimal-core.json',import.meta.url)))))throw Error('absolute minimum audit mismatch');
console.log(JSON.stringify({strict:r.strict,triangle:r.first,last:r.last}));
