import {mkdirSync,writeFileSync,existsSync,readFileSync,renameSync} from 'node:fs';
import {gzipSync} from 'node:zlib';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {loadEnvironment,grade} from './screen-required-1352.mjs';
import {getTranslatedRunner} from './check-translated-1352.mjs';
const dir=process.argv[2];if(!dir)throw Error('usage: node all-required-marks.mjs OUTPUT_DIR');
const G=loadEnvironment(),cross=getTranslatedRunner(G),here=dirname(fileURLToPath(import.meta.url));
const code=readFileSync(join(here,'check-first-physical.mjs'),'utf8');
const a=code.slice(code.indexOf('export function checkTerminal('),code.indexOf('const G=loadEnvironment'));
const verify=new Function(a.replace('export ','')+';return checkTerminal')();
const ordering=[...G.nativeIds.keys()].filter(m=>m!==7&&m!==19).sort((a,b)=>G.nativeIds[a].length-G.nativeIds[b].length);
mkdirSync(dir,{recursive:true});
for(const s of ordering){
 const file=join(dir,'support-'+s+'.json.gz');if(existsSync(file))continue;const rows=[];let count=0;
 for(const id of G.nativeIds[s]){
   const hosts=['7:1352',s+':'+id],v=grade(G,hosts);
   if(v.kind==='unresolved'){const t=cross(hosts);rows.push([id,t]);if(t.proof)count++;}
   else if(v.kind==='signed'||v.kind==='exterior'||v.kind==='capacity'){rows.push([id,{direct:v,verified_joins:verify(G,hosts,v)}]);count++;}
   else {rows.push([id,{structural:v}]);count++;}
 }
 const data={specimen:323,root:'7:1352',required:s,original:G.nativeIds[s],rows,physical:'e9778f9262c67e3d525c92c6d0f464e7412a3735',remaining:rows.filter(r=>r[1].status==='bounded').map(r=>r[0])};
 const bytes=Buffer.from(JSON.stringify(data)+'\n'),sha=createHash('sha256').update(bytes).digest('hex');
 writeFileSync(file+'.tmp',gzipSync(bytes,{level:9}));renameSync(file+'.tmp',file);
 console.log(JSON.stringify({support:s,original:rows.length,excluded:count,remaining:data.remaining.length,raw_sha256:sha}));
}

