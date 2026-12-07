import {readFileSync,writeFileSync} from 'node:fs';
import {basename,dirname} from 'node:path';
import {fileURLToPath} from 'node:url';
import {gunzipSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {execFileSync} from 'node:child_process';
import {loadEnvironment} from './screen-required-1352.mjs';
const [zfile,output]=process.argv.slice(2);if(!zfile||!output)throw Error('usage: node verify-mark-projection.mjs support.json.gz output.json');
const G=loadEnvironment(),raw=gunzipSync(readFileSync(zfile)),rec=JSON.parse(raw),m=rec.required,N=G.N,sha=x=>createHash('sha256').update(x).digest('hex'),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function demand(x,msg){if(!x)throw Error(msg);}
const root=execFileSync('git',['-C',dirname(fileURLToPath(import.meta.url)),'rev-parse','--show-toplevel'],{encoding:'utf8'}).trim(),base='research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/';
const read=(p,ref)=>execFileSync('git',['-C',root,'show',ref+':'+p],{encoding:'utf8',maxBuffer:64*1024*1024});
function take(p,ref,from,to,name){const text=read(p,ref),a=text.indexOf(from),b=text.indexOf(to,a+1);if(a<0||b<a)throw Error('invalid checker');return new Function(text.slice(a,b).replaceAll('export ','')+';return '+name)();}
const direct=take(base+'check-first-physical.mjs','158f590e79cef3e8d645caad68b4bbd1f5c43803','export function checkTerminal','const G=loadEnvironment','checkTerminal'),scalar=take(base+'check-required-third.mjs','4ca003ded87869257ed90f5ba759f0d60e90fbc6','export function incompatible','const [partition]','incompatible');
const txt=read('research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-33-native/fragment-intersection/verify-fragment-contradiction.mjs','e1b2b2d9472802c558c725faf333fbc1e3af7370'),start=txt.indexOf('export function verifyMarkedLeaf('),snippet=txt.slice(start,start+2996);demand(sha(snippet)==='c0a560e0f0331be58ce09278253c3a9da2251c9327ff8dee2bf80a81971d5d2f','independent signed incidence checker');
const leaf=new Function(snippet.replace('export ','')+';return verifyMarkedLeaf')(),negative=G.bans[0].slice();for(const b of G.bans.slice(1))for(let j=0;j<b.length;j++)negative[j]|=b[j];
demand(rec.root==='7:1352'&&rec.specimen===323&&same(rec.original,G.nativeIds[m])&&same(rec.rows.map(r=>r[0]),G.nativeIds[m]),'incomplete original native scope');
const keep=[],types={};let directJoins=0,translatedJoins=0,forced=0;
for(const[id,r]of rec.rows){const hosts=['7:1352',m+':'+id],tab=G.bank.get(hosts[1]);
 if(r.direct){const z=direct(G,hosts,r.direct);demand(z===r.verified_joins,'direct replay');directJoins+=z;types[r.direct.kind]=(types[r.direct.kind]||0)+1;}
 else if(r.structural){demand(!!scalar(G,hosts),'missing incompatibility');types.structural=(types.structural||0)+1;}
 else if(r.proof){const e=leaf({G,bare:G.flags,positives:G.positives,primary:G.bank.get(hosts[0]),secondary:tab,baseDefects:G.D,p1Outside:new Set(),negative},r.proof);demand(same(e,r.checked),'translated replay');translatedJoins+=e.joins;forced+=e.extra_inferred_lines;types[e.terminal]=(types[e.terminal]||0)+1;}
 else {demand(r.status==='bounded','unknown outcome');keep.push(id);}
}
demand(same(keep,rec.remaining),'retained IDs');
const H=new Map(G.bank.get('7:1352')),common=new Set(G.bank.get(m+':'+rec.original[0]).map(e=>e[0]).filter(d=>G.D[d]>0||H.get(d)>0));
for(const id of rec.original){const space=new Set(G.bank.get(m+':'+id).map(e=>e[0]));for(const k of common)if(!space.has(k))common.delete(k);}
const survivors=new Set(keep),before=new Map(),after=new Set();
for(const id of rec.original)for(const[d,t]of G.bank.get(m+':'+id)){if(!t)continue;const arms=G.arms(d,t).sort((a,b)=>a-b);if(arms[0]!==d)continue;
 const p=[...arms,G.rep[t]].find(k=>common.has(k));if(p===undefined)continue;
 const k=d*N+t;if(!before.has(k))before.set(k,{key:k,axis:d,sum:t,common_long:p,previous_carriers:[]});before.get(k).previous_carriers.push(id);if(survivors.has(id))after.add(k);}
const fresh=[...before.values()].filter(v=>!after.has(v.key)&&!G.arms(v.axis,v.sum).some(d=>{const k=d*N+v.sum;return G.bans.some(b=>b[k>>>3]&(1<<(k&7)))})).sort((a,b)=>a.key-b.key);
const result={specimen:323,root:'7:1352',mark:m,checked:rec.original.length,retained:keep,types,direct_joins:directJoins,translated_joins:translatedJoins,forced_lines:forced,all_candidates_contain_nonshort:[...common].sort((a,b)=>a-b),initial_long_families:before.size,remaining_long_families:after.size,additional_family_absences:fresh,raw_sha:sha(raw),compressed_sha:sha(readFileSync(zfile))};writeFileSync(output,JSON.stringify(result)+'\n');console.log(JSON.stringify({mark:m,checked:rec.original.length,retained:keep.length,fresh:fresh.length,physical_joins:directJoins+translatedJoins}));

