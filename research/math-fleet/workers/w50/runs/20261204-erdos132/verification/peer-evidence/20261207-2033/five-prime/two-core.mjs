// Replay the unchanged W50 two-core proof with the new modulus.
import fs from 'node:fs';
import path from 'node:path';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';
const root=process.argv[2];
if(!root) throw Error('pass the research run directory from math-work@38ccda57845c84b442c24c37e21d8f24ae71599a');
function read(p,sha){
 const bytes=fs.readFileSync(p);
 if(createHash('sha1').update('blob '+bytes.length+'\0').update(bytes).digest('hex')!==sha)throw Error('incorrect pinned input: '+p);
 return bytes.toString('utf8');
}
const library=path.join(root,'certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs');
read(library,'1c9fdbd6c7e2dc4fc325cda3a67630848d242b5d');
let src=read(path.join(root,'incidence/mixed-rotations/dyadic-two-core.mjs'),'1ae178dc04b2307da98fbd86253786658e238849');
src=src.replace("'../../certificates/rotation-divisibility/integral-diameter/triangle-census/cyclotomic.mjs'",JSON.stringify(pathToFileURL(path.resolve(library)).href));
src=src.replace('[30,60,90].map','[150].map');
await import('data:text/javascript;base64,'+Buffer.from(src).toString('base64'));
