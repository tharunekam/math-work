import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { dirname } from 'node:path';
import { readFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { gunzipSync } from 'node:zlib';
import { loadEnvironment } from './screen-required-1352.mjs';
const [file]=process.argv.slice(2);if(!file)throw Error('usage: node replay-packed-world.mjs world-ID.json.gz | archive.json');
const input=readFileSync(file),gz=input[0]===31?input:Buffer.from(JSON.parse(input).gzip_base64,'base64'),raw=gunzipSync(gz),ent=JSON.parse(raw);
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(truth,msg)=>{if(!truth)throw Error(msg);},sha=b=>createHash('sha256').update(b).digest('hex');
const root=execFileSync('git',['-C',dirname(fileURLToPath(import.meta.url)),'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim(),base='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/';
const read=(ref,path)=>execFileSync('git',['-C',root,'show',ref+':'+path],{encoding:'utf8',maxBuffer:128*1024*1024});
function take(ref,path,from,to,name){const s=read(ref,path),a=s.indexOf(from),b=s.indexOf(to,a+from.length);check(a>=0&&b>a,'missing helper '+name);return new Function(s.slice(a,b).replaceAll('export ','')+';return '+name)();}
const scalar=take('4ca003ded87869257ed90f5ba759f0d60e90fbc6',base+'check-required-third.mjs','export function incompatible','const [partition]','incompatible');
const direct=take('158f590e79cef3e8d645caad68b4bbd1f5c43803',base+'check-first-physical.mjs','export function checkTerminal','const G=loadEnvironment','checkTerminal');
const s=read('e1b2b2d9472802c558c725faf333fbc1e3af7370','research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fragment-intersection/verify-fragment-contradiction.mjs'),i=s.indexOf('export function verifyMarkedLeaf');
const part=s.slice(i,i+2996);check(sha(part)==='c0a560e0f0331be58ce09278253c3a9da2251c9327ff8dee2bf80a81971d5d2f','changed original-coordinate proof rules');
const leaf=new Function(part.replace('export ','')+';return verifyMarkedLeaf')(),G=loadEnvironment(),negative=G.bans[0].slice();
for(const b of G.bans.slice(1))for(let j=0;j<b.length;j++)negative[j]|=b[j];
const plan=JSON.parse(read('ccd4289129a6b03017589e80b8e5e055b6290a25',base+'next-mark/partition-143.json'));
const q=plan.cases[ent.ordinal];check(ent.complete&&q.secondary===ent.original&&ent.condition==='7:1352'&&ent.specimen===323,'wrong world');
const nodes=new Map(ent.nodes.map(r=>[r.prefix.join('/'),r]));check(nodes.size===ent.nodes.length,'duplicate prefix');
const queue=[['7:1352','19:'+q.secondary]],seen=new Set();let rawRows=0,signed=0,directJoins=0,crossJoins=0,lines=0,terminations=0;
for(let k=0;k<queue.length;k++){
 const hs=queue[k],path=hs.join('/'),r=nodes.get(path);check(r&&!seen.has(path),'missing original signed descendant '+path);seen.add(path);
 if(k===0)check(r.mark===q.chosen.support&&same(r.permitted,q.chosen.ids),'wrong initial domain');
 check(!hs.some(k=>+k.split(':')[0]===r.mark)&&same(r.domain,G.nativeIds[r.mark]),'original whole native domain changed');
 const positives=[],negatives=[];for(const id of r.domain){const failure=scalar(G,hs.concat(r.mark+':'+id));if(failure)negatives.push([id,failure]);else positives.push(id);}
 check(same(negatives,r.structural)&&same(positives,r.permitted)&&same(positives,r.physical.map(p=>p[0])),'missing signed row');
 rawRows+=r.domain.length;signed+=positives.length;
 const children=[];
 for(const [id,p]of r.physical){
   const hosts=hs.concat(r.mark+':'+id);
   if(p.direct){const n=direct(G,hosts,p.direct);check(n===p.verified_joins,'incorrect checked arithmetic');directJoins+=n;terminations++;continue;}
   if(p.status==='bounded'){children.push(id);queue.push(hosts);continue;}
   check(!!p.proof,'absent physical proof');const selected=hosts.map(k=>G.bank.get(k)),D=G.D.slice();
   for(const h of selected.slice(2))for(const [axis,t]of h){check(D[axis]===-1||D[axis]===t,'signed conflict');D[axis]=D[G.opp[axis]]=t;}
   const checked=leaf({G,bare:G.flags,positives:G.positives,primary:selected[0],secondary:selected[1],baseDefects:D,p1Outside:new Set(),negative},p.proof);
   check(same(checked,p.checked),'unverified forced line');crossJoins+=checked.joins;lines+=checked.extra_inferred_lines;terminations++;
 }
 check(same(children,r.children),'incorrect descendant set');
}
check(seen.size===nodes.size,'unreachable nodes');
console.log(JSON.stringify({world:q.secondary,ordinal:ent.ordinal,nodes:seen.size,original_native_rows:rawRows,signed,terminations,direct_joins:directJoins,additional_joins:crossJoins,forced_lines:lines,open:0,raw_sha256:sha(raw),gzip_sha256:sha(gz)}));

