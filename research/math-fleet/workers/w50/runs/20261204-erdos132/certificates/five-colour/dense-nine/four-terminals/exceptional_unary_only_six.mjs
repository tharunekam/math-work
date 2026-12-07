import fs from 'node:fs';
import {createHash} from 'node:crypto';
import {solve} from './exceptional_seven_route.mjs';

const [file,out]=process.argv.slice(2);
const sha=x=>createHash('sha256').update(x).digest('hex');
const raw=fs.readFileSync(file);
if(sha(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('catalogue mismatch');
const result=solve(raw.toString('utf8'),true), roles={};
for(const c of result.cases)for(const [mask,rows] of c.rows)roles[c.key+'/'+mask]=rows;
const data={requirements:'The only unary geometric rejection is an absent normalized face of six sites with at most four colours.',roles:Object.entries(roles).sort(([a],[b])=>a.localeCompare(b)),charts:result.charts,terminals:result.terminals};
const payload=JSON.stringify(data)+'\n';
if(sha(payload)!=='718c0e951f27fcd6368136b752df77e7592bfd451f6f70cc11ff2b8bf0889094')throw Error('unary replay mismatch');
fs.writeFileSync(out,payload);console.log(sha(payload),out);
