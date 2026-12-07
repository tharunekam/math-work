import {readFileSync,writeFileSync,existsSync,mkdirSync,renameSync} from 'node:fs';
import {execFileSync} from 'node:child_process';
import {gzipSync,gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {dirname,join} from 'node:path';
import {fileURLToPath} from 'node:url';
import {loadEnvironment,grade} from './screen-required-1352.mjs';
import {getTranslatedRunner} from './check-translated-1352.mjs';

const here=dirname(fileURLToPath(import.meta.url)),base='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/',root=execFileSync('git',['-C',here,'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim();
const source=(p,ref)=>execFileSync('git',['-C',root,'show',ref+':'+p],{encoding:'utf8',maxBuffer:64*1024*1024});
const checked=source(base+'check-required-third.mjs','4ca003ded87869257ed90f5ba759f0d60e90fbc6');
const scalar=new Function(checked.slice(checked.indexOf('export function incompatible'),checked.indexOf('const [partition]')).replace('export ','')+';return incompatible')();
const phys=source(base+'check-first-physical.mjs','158f590e79cef3e8d645caad68b4bbd1f5c43803');
const replayDirect=new Function(phys.slice(phys.indexOf('export function checkTerminal'),phys.indexOf('const G=loadEnvironment')).replace('export ','')+';return checkTerminal')();
const plan=JSON.parse(source(base+'next-mark/partition-143.json','ccd4289129a6b03017589e80b8e5e055b6290a25')).cases;
const G=loadEnvironment(),cross=getTranslatedRunner(G),[outdir,FROM,TO]=process.argv.slice(2);
const start=Number(FROM),stop=Number(TO);
if(!outdir||!Number.isInteger(start)||!Number.isInteger(stop)||start<18||stop>143||start>=stop)throw Error('usage: node solve-unreserved-1352.mjs OUTDIR START END (18 <= START < END <= 143)');
mkdirSync(outdir,{recursive:true});
const digest=bytes=>createHash('sha256').update(bytes).digest('hex');
function packet(prefix,mark,allowed){
 const permitted=[],structural=[];
 for(const id of G.nativeIds[mark]){const rejection=scalar(G,prefix.concat(mark+':'+id));if(rejection)structural.push([id,rejection]);else permitted.push(id);}
 if(allowed&&JSON.stringify(permitted)!==JSON.stringify(allowed))throw Error('initial partition mismatch');
 return {prefix,mark,domain:G.nativeIds[mark],structural,permitted,physical:[],children:[]};
}
for(let k=start;k<stop;k++){
 const q=plan[k],world=q.secondary,save=join(outdir,'world-'+world+'.json.gz');
 if(existsSync(save)){const a=JSON.parse(gunzipSync(readFileSync(save)));if(a.ordinal!==k||a.original!==world||!a.complete)throw Error('wrong resume record');continue;}
 const cache=join(outdir,'world-'+world);mkdirSync(cache,{recursive:true});
 const queue=[['7:1352','19:'+world]],nodes=[];
 for(let n=0;n<queue.length;n++){
   const prefix=queue[n],id=prefix.map(r=>r.replace(':','-')).join('_'),checkpoint=join(cache,id+'.json.gz');
   let r;
   if(existsSync(checkpoint)){r=JSON.parse(gunzipSync(readFileSync(checkpoint)));if(JSON.stringify(r.prefix)!==JSON.stringify(prefix))throw Error('changed checkpoint');}
   else{
     if(!n)r=packet(prefix,q.chosen.support,q.chosen.ids);
     else {const used=new Set(prefix.map(i=>+i.split(':')[0]));let best=null;
       const preferred=[3,5,21,24,29,13,0,27,18,4,25,20,1,2,6,8,9,10,11,12,14,15,16,17,22,23,26,28,30,31,32,33,34,35];
       for(const m of preferred.filter(x=>!used.has(x))){const v=packet(prefix,m,null);if(!best||v.permitted.length<best.permitted.length)best=v;if(!v.permitted.length)break;}
       if(!best)throw Error('full 36-native compatible assignment retained at '+prefix.join('/')+'; save for ambient verification');r=best;
     }
     for(const next of r.permitted){const h=prefix.concat(r.mark+':'+next),v=grade(G,h);
       const res=v.kind==='unresolved'?cross(h):{direct:v,verified_joins:replayDirect(G,h,v)};
       r.physical.push([next,res]);if(res.status==='bounded')r.children.push(next);
     }
     const bytes=gzipSync(JSON.stringify(r));writeFileSync(checkpoint+'.tmp',bytes);renameSync(checkpoint+'.tmp',checkpoint);
     console.log(JSON.stringify({world,mark:r.mark,prefix,eligible:r.permitted.length,new_prefixes:r.children.length,elapsed_s:Math.round(process.uptime())}));
   }
   queue.push(...r.children.map(i=>prefix.concat(r.mark+':'+i)));nodes.push(r);
 }
 const bytes=Buffer.from(JSON.stringify({specimen:323,condition:'7:1352',ordinal:k,original:world,domain_pin:'ccd4289129a6b03017589e80b8e5e055b6290a25',signed_inputs:'985a6c68adf26d8fc17694c676748293c2cf29e1',nodes,complete:true})+'\n');
 writeFileSync(save+'.tmp',gzipSync(bytes,{level:9}));renameSync(save+'.tmp',save);
 console.log(JSON.stringify({closed:world,ordinal:k,nodes:nodes.length,eligible:nodes.reduce((s,r)=>s+r.permitted.length,0),raw_sha256:digest(bytes)}));
}

