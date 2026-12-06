import {readFileSync,writeFileSync,mkdtempSync,rmSync} from 'node:fs';
import {tmpdir} from 'node:os';
import {join} from 'node:path';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
const sha=s=>createHash('sha256').update(s).digest('hex');
const src=readFileSync(process.argv[2]||new URL('./verify-simultaneous-special-chart.mjs',import.meta.url),'utf8');
if(sha(src)!=='9410f6a5956f8691ec60fb46f983c7261540f52d808df996b5e3806595fc8f11')throw Error('pinned verifier bytes differ');
function replace(s,a,b){if(s.split(a).length!==2)throw Error('replacement is not unique: '+a);return s.replace(a,b)}
const shape=replace(src,'if(type){count++;',"if(type){assert(F===1-major&&s%3===Math.floor(s/3)%3&&type===2,'frontier shape');count++;");
let filtered=replace(src,'function addR(R,rep,D){',`function addR(R,rep,D){
 if(rep>=0){const same=R>>(9*Math.floor(rep/9))&511;
  assert(pop(same)===2&&(same&1),'repeated cell not normalized');
  if(!(same&((1<<3)|(1<<6))))return; // difference parallel to fixed short q
 }`);
filtered=replace(filtered,'patterns[1].size===2808','patterns[1].size===1404');
filtered=replace(filtered,'[36,54][k]','[36,27][k]');
filtered=replace(filtered,'[294,857][k]','[294,589][k]');
filtered=replace(filtered,"assert(count===36&&hist['0,2']===18&&hist['1,2']===18&&types[2]===36,'result mismatch');","assert(count===0,'result mismatch');");
const d=mkdtempSync(join(tmpdir(),'w102-wj15-'));
try{
 for(const [name,s,h] of [['shape',shape,'62d9bc092f3a7a612d1f5c4579629121b821c4ff21cb54ae078df7c771bda14c'],['filtered',filtered,'7a93dd26a8df4c83c62e4274b96ea2fea96b0303f73516686a4eb485419b19fb']]){
  if(sha(s)!==h)throw Error('generated source digest mismatch '+name);
  const f=join(d,name+'.mjs');writeFileSync(f,s);const r=spawnSync(process.execPath,[f],{encoding:'utf8'});
  process.stdout.write(r.stdout||'');process.stderr.write(r.stderr||'');if(r.status!==0)throw Error(name+' replay failed: '+r.status);
 }
}finally{rmSync(d,{recursive:true,force:true})}
