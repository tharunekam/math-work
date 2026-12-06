import {readFileSync,writeFileSync} from 'node:fs';
import {join,resolve,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
import {loadInputs} from '../../nonvector-plane-1/bare-after-39/ambient-mining/signed-gluing/verify.mjs';
const work=resolve(process.argv[2]), specimen=resolve(dirname(fileURLToPath(import.meta.url)),'../..');
const mining=join(specimen,'nonvector-plane-1/bare-after-39/ambient-mining');
const nr=join(specimen,'template-bank/joint-independent/global-cap');
const read=(d,p)=>JSON.parse(readFileSync(join(d,p)));
const digest=b=>createHash('sha256').update(b).digest('hex');
const requireValue=(b,m)=>{if(!b)throw Error(m);};
const {A,negative:mask}=loadInputs(),n=2187;
const main=read(mining,'signed-gluing/complete-census-636579.json');
const late=read(nr,'native-36-all-signed-gluings.json'),vertical=read(nr,'vertical-short-hole-638103.json');
function arms(d,t){return [...new Set([d,A.rep[A.plus(d,t)],A.rep[A.minus(d,t)]])];}
function canonical(code){const d=Math.floor(code/n),t=code%n;return Math.min(...arms(d,t))*n+t;}
function forbid(d,t){for(const e of arms(d,t)){const k=e*n+t;mask[k>>3]|=1<<(k&7);}}
for(const [d,t] of [...main.other_native_exclusions,...main.direct_signed_families,...main.extra_signed_families.map(x=>x.forbid)])forbid(d,t);
requireValue(digest(mask)===main.global_signed_sha256&&main.global_signed_cells===636579,'636579 union');
for(const r of late.further_unsupported_long_orbits)forbid(r.d,r.t);
requireValue(digest(mask)===late.global_sha256&&late.global_cells===636591,'636591 native union');
const delta=inflateSync(Buffer.from(vertical.delta_zlib_base64,'base64'));
requireValue(delta.length===mask.length&&digest(delta)===vertical.delta_sha256,'invalid structural delta');
for(let i=0;i<mask.length;i++)mask[i]|=delta[i];
requireValue(digest(mask)==='f3d06b8e9b0feb33468629be4acaa229e9ebd616312073c11a5a08f7dd966d42','638103 union');
writeFileSync(join(work,'forbidden.bin'),mask);
const edges=new Map(main.edges.map(([x,ys])=>[canonical(x),ys.map(canonical)]));
const lines=[];let implications=0;
for(const source of [...edges.keys()].sort((a,b)=>a-b)){
 const seen=new Set([source]),queue=[source];
 for(let i=0;i<queue.length;i++)for(const next of edges.get(queue[i])??[])if(!seen.has(next)){seen.add(next);queue.push(next);}
 for(const target of queue.slice(1).sort((a,b)=>a-b)){lines.push('I '+source+' '+target);implications++;}
}
const cm=read(mining,'signed-closure-clause-manifest.json');
let conjunctions=0;
for(const b of cm.blocks){
 const raw=readFileSync(join(mining,b.path));requireValue(digest(raw)===b.sha256,'signed conjunction checksum');
 for(const r of JSON.parse(raw).rows){const keys=r.cells.map(canonical);requireValue(new Set(keys).size===keys.length&&keys.length>=2&&keys.length<=7,'bad conjunction');
   lines.push('C '+keys.length+' '+keys.join(' '));conjunctions++;}
}
requireValue(conjunctions===8453&&edges.size===353&&implications>=390,'geometry certificate census');
const rules=lines.join('\n')+'\n';writeFileSync(join(work,'signed-rules.txt'),rules);
console.log(JSON.stringify({signed_cells:638103,antecedents:edges.size,implications,conjunctions,rule_digest:digest(rules)}));
