// Run with Node, passing the run directory from math-work commit
// 38ccda57845c84b442c24c37e21d8f24ae71599a as the sole argument.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
import {rankOneNormSieve} from './norm-sieve.mjs';
const base = process.argv[2];
if(!base) throw Error('pass the pinned W50 run root as the first argument');
const dir=path.join(base,'incidence','mixed-rotations');
function source(file,expected){
 const bytes=fs.readFileSync(file), hash=createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex');
 if(hash!==expected)throw Error('source pin mismatch: '+file);
 return bytes.toString('utf8');
}
function change(s,before,after){
 if(!s.includes(before)||s.indexOf(before)!==s.lastIndexOf(before))throw Error('ambiguous adaptation: '+before);
 return s.replace(before,after);
}
async function moduleText(s){return import('data:text/javascript;base64,'+Buffer.from(s,'utf8').toString('base64'));}
const old=source(path.join(dir,'dyadic-exponent-bound.mjs'),'d9315c537b410310e808a278ce4ae71bdfeffd5b');
let cut=change(old,'2n * 10n ** 18n * err','4n * 10n ** 18n * err');
cut=change(cut,'[30, 1],\n      [60, 2],\n      [90, 1]','[150, 1]');
cut=change(cut,'console.log(JSON.stringify(certifyDyadicCutoff(), null, 2));','export default certifyDyadicCutoff();');
const bounds=(await moduleText(cut)).default;
const sufficient=rankOneNormSieve(150,bounds.models[0].feasible);
console.log(JSON.stringify({bounds,sufficient},null,2));
