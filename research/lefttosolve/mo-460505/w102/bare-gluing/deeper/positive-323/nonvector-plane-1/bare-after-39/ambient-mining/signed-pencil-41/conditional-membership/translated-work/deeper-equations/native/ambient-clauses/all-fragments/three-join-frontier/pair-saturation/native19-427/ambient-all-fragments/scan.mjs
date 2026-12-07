import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {inflateSync} from 'node:zlib';
const base=path.resolve(path.dirname(fileURLToPath(import.meta.url)));
let corpus=base;
while(path.basename(corpus)!=='positive-323'){const next=path.dirname(corpus);if(next===corpus)throw Error('run inside the specimen 323 archive');corpus=next}
const read=f=>JSON.parse(fs.readFileSync(f,'utf8'));
const sha256=b=>createHash('sha256').update(b).digest('hex');
const N=2187;
const tile=new Uint16Array(81*81);
for(let i=0;i<81;i++)for(let j=0;j<81;j++)for(const k of [1,3,9,27])tile[81*i+j]+=(Math.floor(i/k)+Math.floor(j/k))%3*k;
const add=(i,j)=>tile[i%81*81+j%81]+81*tile[Math.floor(i/81)*81+Math.floor(j/81)];
const neg=Array.from({length:N},(_,i)=>add(i,i));
const sub=(x,y)=>add(x,neg[y]);
const rep=x=>Math.min(x,neg[x]);
const fam=(d,s)=>Math.min(rep(d),rep(add(d,s)),rep(sub(d,s)))*N+s;
function original(sample){let out=new Map([[1,0]]);for(const triple of sample.specification){const ps=triple.map((i,j)=>3*parseInt(sample.rows[i].join(''),3)+(sample.phases[i]+Number(j===2))%3),s=ps.reduce(add,0);for(let j=0;j<3;j++)for(let k=0;k<j;k++){let d=rep(sub(ps[j],ps[k]));if(out.has(d)&&out.get(d)!==s)throw Error('root mismatch');out.set(d,s)}}if(out.size!==109)throw Error('root count');return out}
function signedCompatibility(absolute,base,selected){
 const labels=new Map(base),all=Array.isArray(selected)?selected:[selected];for(const key of all){const extraAxis=Math.floor(key/N),total=key%N;for(const d of [extraAxis,rep(add(extraAxis,total)),rep(sub(extraAxis,total))]){if(labels.has(d)&&labels.get(d)!==total)throw Error('conflicting assumption');labels.set(d,total)}}
 const lookup=new Int32Array(N*N);
 for(let d=1;d<N;d++)if(d===rep(d))for(let t=0;t<N;t++){
   if(t===d||t===neg[d])continue;
   const left=rep(add(d,t)),right=rep(sub(d,t)),h=Math.min(d,left,right)*N+t;
   const ok=(a)=>!((absolute[(a*N+t)>>3]>>((a*N+t)&7))&1)&&(!labels.has(a)||labels.get(a)===t);
   if(ok(d)&&ok(left)&&ok(right))lookup[d*N+t]=h+1;
 }
 return {labels,lookup}
}
function signedPlane(raw,labels,baseKeys,record){
 const state=new Uint8Array(raw),uses=new Uint8Array(N),events=[];
 const pars=[...labels].map(([d,t])=>[d,t,baseKeys.has(fam(d,t))?0:1]);
 for(let round=0;round<N;round++){
  let changed=0;for(let x=0;x<N;x++)if(state[x]===1){
   for(const [d,t,need] of pars)for(const delta of [d,neg[d]]){
    const y=add(x,delta),z=sub(t,add(x,y));if(y>=z)continue;
    for(const [u,v] of [[y,z],[z,y]]){if(!state[u])continue;
     if(state[v]!==0&&state[u]!==state[v])return {conflict:[x,u,v,d,t,state[u],state[v]],state,uses,events};
     if(!state[v]){state[v]=state[u];uses[v]=uses[x]|uses[u]|need;if(record)events.push([x,u,v,d,t,state[v]]);changed++}
    }
   }
  }if(!changed)break;
 }
 const inside=[];for(let i=0;i<N;i++)if(state[i]===1)inside.push(i);
 return {state,uses,events,inside}
}
function writeVar(list,k){while(k>=128){list.push((k&127)|128);k=Math.floor(k/128)}list.push(k)}
function scanPlanes(data,start,end,base,abs,root){
 const physically=data.flags,origin=data.origin;
 const {labels,lookup}=signedCompatibility(abs,base,root),baseKeys=new Set([...base].map(([d,t])=>fam(d,t)));
 const winners=new Map,allEvents=[],stats={planes:0,new_inside:0,new_exterior:0,maximum_forced_plane:0,base_only_winners:0,root_required_winners:0,total_prescribed_signs:labels.size},problems=[];
 for(let f=start;f<end;f++){
  const input=physically.subarray((f-origin)*N,(f-origin+1)*N),r=signedPlane(input,labels,baseKeys,true);stats.planes++;
  if(r.conflict||r.inside.length>27){problems.push([f,r.conflict||r.inside]);continue}
  stats.maximum_forced_plane=Math.max(stats.maximum_forced_plane,r.inside.length);
  for(const e of r.events){allEvents.push([f,...e]);if(e[5]===1)stats.new_inside++;else stats.new_exterior++}
  for(let i=0;i<r.inside.length;i++)for(let j=0;j<i;j++){
    const x=r.inside[i],y=r.inside[j],d=rep(sub(x,y)),sum=add(x,y),pre=!!(r.uses[x]||r.uses[y]);
    for(let z=0;z<N;z++)if(r.state[z]===2){
      let h=lookup[d*N+add(sum,z)]-1;if(h<0)continue;const need=pre||!!r.uses[z],old=winners.get(h);
      if(!old||old[4]&&!need)winners.set(h,[f,x,y,z,need]);
    }
  }
 }
 let w=[],last=0;const sorted=[...winners.keys()].sort((a,b)=>a-b);
 for(const h of sorted){let [f,x,y,z,needs]=winners.get(h);writeVar(w,h-last);last=h;[f,x,y,z,Number(needs)].forEach(n=>writeVar(w,n));if(needs)stats.root_required_winners++;else stats.base_only_winners++}
 let e=[];for(const row of allEvents)row.forEach(v=>writeVar(e,v));
 const wb=Uint8Array.from(w),eb=Uint8Array.from(e);
 return {scope:'specimen 323, direct signed propagation within each original marked plane',root,first_marked_plane:start,end_exclusive:end,statistics:stats,signed_events:allEvents.length,direct_physical_conflicts:problems,
  event_codec:'Seven ULEB128 values per signed join: f, positive anchor, known endpoint, inferred endpoint, signed axis, signed total, inferred polarity',
  events_b64:Buffer.from(eb).toString('base64'),events_sha256:sha256(eb),witness_codec:'Unsigned LEB128. Sorted family-key difference, fragment number, positive x, positive y, exterior z, root-use flag; previous key starts at zero.',
  witnesses_b64:Buffer.from(wb).toString('base64'),witnesses_sha256:sha256(wb),witnessed_families:winners.size}
}
const [first,last,mode,filename]=process.argv.slice(2);
const start=Number(first),end=Number(last);
if(!Number.isInteger(start)||!Number.isInteger(end)||start<0||end>3481||start>=end||!['root','four-shorts'].includes(mode)||!filename)throw Error('usage: node scan.mjs first end_exclusive root|four-shorts output.json');
const src=read(path.join(corpus,'short-domain/direct-census.json'));
const rooted=original(src.sample_record);
const flags=new Uint8Array(3481*N);
for(const offset of [0,1150,2300,3450]){
 const data=read(path.join(corpus,'short-domain','bare-physical-flags-'+offset+'.json')),raw=inflateSync(Buffer.from(data.flags_zlib_base64,'base64'));
 if(data.plane_start!==offset||sha256(raw)!==data.sha256||raw.length!==N*data.planes)throw Error('wrong physical block');
 flags.set(raw,offset*N);
}
const overlay=read(path.join(corpus,'nonvector-plane-1/conditional-39/native-host-check/marked-635162/bare-physical-class-4586-overlay.json'));
if(sha256(flags)!==overlay.baseline_sha256)throw Error('bare checksum');
for(const point of overlay.new_exterior_indices){if(flags[point])throw Error('overlapping overlay');flags[point]=2}
if(sha256(flags)!=='6118b3248ead3ff9804931b764cefa738409f2d417ba3339c8508da0816971ea')throw Error('point polarity checksum');
const archive=read(path.join(corpus,'template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/absolute-signed-638235.json')),absolute=inflateSync(Buffer.from(archive.bitmask_zlib_base64,'base64'));
if(sha256(absolute)!=='3f5aa35610193a3e6105955bfa90ce3986a68437234c9e44ec8ed13c6a6c3584')throw Error('absolute mask checksum');
const hypothesis=mode==='root'?246581:[246581,1651185,1701486,1987983,2114829];
const result=scanPlanes({flags,origin:0},start,end,rooted,absolute,hypothesis);
fs.writeFileSync(filename,JSON.stringify(result)+'\n',{flag:'wx'});
console.log(JSON.stringify({range:[start,end],mode,unique:result.witnessed_families,events:result.signed_events,physical_conflicts:result.direct_physical_conflicts}));
