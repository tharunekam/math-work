import {readFileSync,writeFileSync,mkdirSync} from 'node:fs';
import {resolve,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {build} from './build.mjs';
function strip(src,comments=true){const s=src.split('\n').filter(x=>!x.startsWith('import ')&&!x.startsWith('#print axioms ')).join('\n');if(!comments)return s.trim();let out='',depth=0,str=false;for(let i=0;i<s.length;i++){const d=s.slice(i,i+2),c=s[i];if(depth){if(d==='/-'){depth++;i++;}else if(d==='-/'){depth--;i++;}else if(c==='\n')out+='\n';continue;}if(str){out+=c;if(c==='\\')out+=s[++i];else if(c==='"')str=false;continue;}if(d==='/-'){depth=1;i++;continue;}if(d==='--'){while(i<s.length&&s[i]!=='\n')i++;out+='\n';continue;}if(c==='"')str=true;out+=c;}if(depth||str)throw Error('unclosed lexical delimiter');return out.split('\n').map(x=>x.trimEnd()).join('\n').replace(/\n{3,}/g,'\n\n').trim();}

const here=fileURLToPath(new URL('.',import.meta.url)),worker=resolve(here,'../../../../..'),dir=process.argv[2];
if(!dir)throw Error('usage: node assemble.mjs OUTPUT_DIRECTORY');
mkdirSync(dir,{recursive:true});
const data=build(dir),pinned=JSON.parse(readFileSync(join(here,'orders.json'),'utf8'));
if(JSON.stringify(data)!==JSON.stringify(pinned))throw Error('Physical decisions or emitted Lean sources differ');
const layout=JSON.parse(readFileSync(join(here,'layout.json'),'utf8'));
const parts=Object.values(layout.modules).map(path=>strip(readFileSync(join(worker,path),'utf8')));
for(let n=3;n<=21;n++)parts.push(strip(readFileSync(join(dir,'Packet'+String(n).padStart(2,'0')+'.lean'),'utf8'),false));
parts.push(strip(readFileSync(join(here,'SlotFinal.lean'),'utf8')));
const source=layout.imports+'\n\n'+parts.join('\n\n')+'\n\n'+layout.exported+'\n';
const digest=createHash('sha256').update(source).digest('hex');
if(Buffer.byteLength(source)!==layout.bytes||digest!==layout.sha256||!readFileSync(join(here,'candidate.lean')).equals(Buffer.from(source)))throw Error('Canonical source reconstruction differs');
console.log(JSON.stringify({bytes:Buffer.byteLength(source),source_sha256:digest,orders:data.length,graph_nodes:data.reduce((a,r)=>a+r.nodes,0),cache_writes:data.reduce((a,r)=>a+r.sources,0),maximum_slots:Math.max(...data.map(r=>r.peak))}));
