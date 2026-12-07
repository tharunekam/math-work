import { execFileSync } from 'node:child_process';
import { dirname,join } from 'node:path';
import { readFileSync,writeFileSync,mkdtempSync,rmSync,existsSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { fileURLToPath } from 'node:url';
import { createHash } from 'node:crypto';
import { loadEnvironment,grade } from '../screen-required-1352.mjs';
import { getTranslatedRunner } from '../check-translated-1352.mjs';

const base='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/';
const allowed=[1731,1733,1289,1290,1291,1292,4613,4614,4657,4659,1365,1366,1367,1368,4693,4694];
const cwd=dirname(fileURLToPath(import.meta.url));
const root=execFileSync('git',['-C',cwd,'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim();
const read=(c,p)=>execFileSync('git',['-C',root,'show',c+':'+p],{encoding:'utf8',maxBuffer:128*1024*1024});
const planPin='ccd4289129a6b03017589e80b8e5e055b6290a25';
const tree=process.env.GITHUB_SHA;
if(!/^[a-f0-9]{40}$/.test(tree) || process.env.GITHUB_REF!=='refs/heads/research/math-fleet/w102')throw Error('wrong checkout');
const request=JSON.parse(read(tree,base+'hosted/requests/ordered-002-017.json'));
if(request.plan!==planPin || JSON.stringify(request.allowed)!==JSON.stringify(allowed)||request.limit_minutes!==53)throw Error('invalid reservation');
const files=[
 ['../screen-required-1352.mjs','985a6c68adf26d8fc17694c676748293c2cf29e1'],
 ['../check-translated-1352.mjs','7e5f972db56ad41126676a06e701861caf742538'],
 ['../check-first-physical.mjs','158f590e79cef3e8d645caad68b4bbd1f5c43803'],
 ['cas.py','986a380f1b7b939816af3a815968cfebd2f260e6'],
 ['advance.mjs',request.driver_commit]
];
for(const [relative,c] of files){
 if(!/^[a-f0-9]{40}$/.test(c))throw Error('unverified source commit');
 const path=relative.startsWith('../')?base+relative.slice(3):base+'hosted/'+relative;
 if(read(c,path)!==readFileSync(join(cwd,relative),'utf8'))throw Error('pinned program changed '+relative);
}
const plan=JSON.parse(read(planPin,base+'next-mark/partition-143.json')).cases.slice(2,18);
if(JSON.stringify(plan.map(r=>r.secondary))!==JSON.stringify(allowed))throw Error('disjoint reservation changed');
const x=read(files[2][1],base+'check-first-physical.mjs'),pos=x.indexOf('export function checkTerminal(');
const snippet=x.slice(pos,pos+1469);
if(createHash('sha256').update(snippet).digest('hex')!=='68cb8f894f7f79514de766d5221772b6b49991a2a351767a5578724bebf5612b')throw Error('unverified physical verifier');
const checkDirect=new Function(snippet.replace('export ','')+';return checkTerminal')();
const env=loadEnvironment(),cross=getTranslatedRunner(env),tmp=mkdtempSync(join(tmpdir(),'w102-1352-required-')),file=join(tmp,'packet.json');
const clock=Date.now(),out=[];
function cas(mode,path,data){
 if(data!==undefined)writeFileSync(file,JSON.stringify(data)+'\n');
 const ref=execFileSync('python3',[join(cwd,'cas.py'),mode,base+path,file],{cwd:root,encoding:'utf8',maxBuffer:4*1024*1024}).trim();
 if(ref==='ABSENT')return null;
 if(!/^[0-9a-f]{40}$/.test(ref))throw Error('unverified writer response');
 return {ref,data:JSON.parse(readFileSync(file,'utf8'))};
}
try{
 outer:for(const r of plan){
   const {support,ids}=r.chosen,dir='third-physical/row-'+r.secondary+'/';
   const checkpoint=cas('get',dir+'complete.json');
   if(checkpoint){
      if(JSON.stringify(checkpoint.data.full_signed_domain)!==JSON.stringify(ids)||checkpoint.data.mandatory!==support)throw Error('changed completed root');
      out.push([r.secondary,'previously complete',checkpoint.ref]);continue;
   }
   const rawSources=[],remaining=[];
   for(let i=0;i<ids.length;i+=25){
      if(Date.now()-clock>request.limit_minutes*60_000)break outer;
      const path=dir+'range-'+String(i).padStart(3,'0')+'.json';
      const fixed=['7:1352','19:'+r.secondary],block=ids.slice(i,i+25);
      let saved=cas('get',path);
      if(!saved){
        const records=block.map(id=>{const hosts=fixed.concat(support+':'+id),v=grade(env,hosts);
          return [id,v.kind==='unresolved'?cross(hosts):{direct:v,verified_joins:checkDirect(env,hosts,v)}];});
        saved=cas('put',path,{under:fixed,required:support,frozen_plan:planPin,offset:i,records});
      }
      const v=saved.data;
      if(JSON.stringify(v.under)!==JSON.stringify(fixed)||v.required!==support||v.offset!==i||v.frozen_plan!==planPin||JSON.stringify(v.records.map(x=>x[0]))!==JSON.stringify(block))throw Error('mismatched positive prefix');
      rawSources.push([path,saved.ref]);remaining.push(...v.records.filter(i=>i[1].status==='bounded').map(i=>i[0]));
      console.log(JSON.stringify({secondary:r.secondary,mark:support,index:i,physical:v.records.length,ref:saved.ref}));
   }
   const final={specimen:323,root:['7:1352','19:'+r.secondary],mandatory:support,full_signed_domain:ids,raw_sources:rawSources,remaining,verifier:['158f590e79cef3e8d645caad68b4bbd1f5c43803','7e5f972db56ad41126676a06e701861caf742538']};
   const saved=cas('put',dir+'complete.json',final);out.push([r.secondary,remaining.length,saved.ref]);
 }
 console.log(JSON.stringify({base:tree,request:planPin,completed:out,pending_originals:allowed.filter(id=>!out.some(q=>q[0]===id))}));
}finally{rmSync(tmp,{recursive:true,force:true});}
