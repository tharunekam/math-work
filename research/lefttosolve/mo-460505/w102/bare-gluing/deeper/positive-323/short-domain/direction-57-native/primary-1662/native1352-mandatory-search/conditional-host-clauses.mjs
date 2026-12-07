import { readFileSync,writeFileSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import { join,dirname } from 'node:path';
import {createHash} from 'node:crypto';
import {loadEnvironment} from './screen-required-1352.mjs';
const [premDir,planFile,outfile]=process.argv.slice(2);
if(!outfile)throw Error('usage: node conditional-host-clauses.mjs downloaded-premises partition-143.json output.json');
const G=loadEnvironment(),N=G.N,sha=b=>createHash('sha256').update(b).digest('hex'),get=k=>JSON.parse(readFileSync(join(premDir,k+'.json'))),root=dirname(fileURLToPath(import.meta.url));
const check=(p,m)=>{if(!p)throw Error(m);};function leb(b){let n=0;return {next(){let v=0;for(let k=0;k<5;k++){check(n<b.length,'truncated variable integer');const c=b[n++];v+=(c&127)*128**k;if(c<128)return v;}throw Error('invalid variable integer');},has:()=>n<b.length};}
function proofClauses(p){const bytes=Buffer.from(p.packed_base64,'base64');check(sha(bytes)===p.packed_sha256,'triangle hash');const r=leb(bytes),seq=()=>Array.from({length:r.next()},()=>r.next()),rows=[];for(let j=r.next();j-->0;){rows.push(seq());r.next();for(let i=2*r.next();i-->0;)r.next();r.next();r.next();seq();seq();for(let i=5*r.next();i-->0;)r.next();}check(!r.has()&&rows.length===2784,'triangle rows');return rows;}
function original(p){const r=leb(Buffer.from(p.packed_base64,'base64')),dict=[],rows=[];for(let x=0,i=r.next();i-->0;){x+=r.next();dict.push(x);}let prev=[];for(let i=0;i<p.clauses;i++){const n=r.next(),m=r.next(),a=prev.slice(0,n);for(let j=0,v=a.at(-1)||0;j<m;j++){v+=r.next();a.push(v);}rows.push(a.map(k=>dict[k]));prev=a;}check(!r.has()&&rows.length===73237,'original clauses');return rows;}
const where=new Map(),sources={},arrows=new Map();
function addClause(src,index,a){if(!Array.isArray(a)||!a.length)throw Error('empty archived input');const k=a[0];if(!where.has(k))where.set(k,[]);where.get(k).push([src,index,a]);sources[src]=(sources[src]||0)+1;}
function arrow(a,b,src,id){if(!arrows.has(a))arrows.set(a,[]);arrows.get(a).push([b,src,id]);}
const p=get('old');original(p).forEach((a,i)=>addClause('old',i,a));p.separate_later_clauses.literal_sets.forEach((a,i)=>addClause('later',i,a));proofClauses(get('triangles')).forEach((a,i)=>addClause('triangles',i,a));
for(const src of ['p0','p1','p2','p3']){const o=get(src),count=o.count||o.rows||o.pairs||o.records.length,b=Buffer.alloc(8*count);let i=0,a=0,y=0;
 const emit=(x,z)=>{check(i<count&&x<z,src+' order');b.writeUInt32LE(x,i*8);b.writeUInt32LE(z,i*8+4);addClause(src,i++,[x,z]);a=x;y=z;};
 if(src==='p3'){for(const q of o.records)emit(q[0],q[1]);}
 else{const r=leb(Buffer.from(o.packed_base64||o.leb128_base64,'base64'));if(src==='p0')while(r.has()){const x=a+r.next(),m=r.next();for(let j=0,z=0;j<m;j++){z+=r.next();emit(x,z);}}else while(r.has()){const d=r.next(),x=a+d,z=(d?0:y)+r.next();emit(x,z);}}
 const expected=o.raw_le_u32_pairs_sha256||o.raw_pair_sha256||o.raw_pairs_LE_u32_sha256||o.packed_sorted_pair_sha256;check(i===count&&sha(b)===expected,src+' signed pair bytes');}
const canonical=c=>G.code(G.rep[Math.floor(c/N)],c%N);
for(const [i,[a,bs]]of get('edges').edges.entries())for(const b of bs)arrow(canonical(a),canonical(b),'physical_edges',i);
const wing=get('wing'),rad=Buffer.from(wing.raw_records_base64,'base64');check(sha(rad)===wing.raw_sha256&&rad.length===4709*23,'wing records');for(let o=0,i=0;o<rad.length;o+=23,i++)for(const k of [13,15,17,19])arrow(rad.readUInt32LE(o),N*rad.readUInt16LE(o+k),'four_shorts',i);
const lasts=get('signed'),last=Buffer.from(lasts.records_base64,'base64');check(sha(last)===lasts.raw_sha256&&last.length===2376*18,'unique-carrier signed positives');for(let o=0,i=0;o<last.length;o+=18,i++)arrow(last.readUInt32LE(o),last.readUInt32LE(o+4),'signed_successors',i);
const bare=new Set();for(let d=1;d<N;d++)if(G.D[d]>=0)bare.add(G.code(G.rep[d],G.D[d]));
function witness(hosts){const values=new Set(bare);for(const h of hosts)for(const [d,t]of G.bank.get(h))values.add(G.code(d,t));
 const edges=[],assigned=new Map(),shorts=new Set();for(const a of values){const d=Math.floor(a/N),t=a%N;for(const z of G.arms(d,t)){const cell=z*N+t,m=G.bans.findIndex(b=>b[cell>>>3]&(1<<(cell%8)));if(m!==-1)return {edges,negative:[a,z,t,m]};const prev=assigned.get(z);if(prev!==undefined&&prev!==t)return{edges,conflict:[z,prev,t]};assigned.set(z,t);}if(!t)shorts.add(d);
   for(const q of arrows.get(a)||[])if(!values.has(q[0])){values.add(q[0]);edges.push([a,...q]);}}
 const small=[...shorts];for(let i=0;i<small.length;i++)for(let j=0;j<i;j++)for(const z of [G.rep[G.add(small[i],small[j])],G.rep[G.sub(small[i],small[j])]])if(shorts.has(z))return{edges,cap:[small[i],small[j],z]};
 for(const k of values)for(const [src,i,c] of where.get(k)||[])if(c.every(x=>values.has(x)))return{edges,clause:[src,i,c]};
 return null;}
const plan=JSON.parse(readFileSync(planFile)),cases=[],kill=[],barred={};let proved=0,eligible=0,total=0;
for(const r of plan.cases){const hs=['7:1352','19:'+r.secondary],own=witness(hs);if(own){kill.push([r.secondary,own]);continue;}const examined=[];for(const k of r.chosen.ids){total++;const proof=witness(hs.concat(r.chosen.support+':'+k));if(proof){examined.push([k,proof]);proved++;const tag=proof.clause?.[0]||Object.keys(proof).find(s=>s!=='edges');barred[tag]=(barred[tag]||0)+1;}else eligible++;}cases.push({secondary:r.secondary,required:r.chosen.support,rejected:examined});}
const out={scope:'Fixed 7#1352 branch of rooted specimen 323',plan:'ccd4289129a6b03017589e80b8e5e055b6290a25',sources,antecedents:arrows.size,complete_at_native19:kill,cases,tested_third:total,proved_third:proved,remaining_third:eligible,barred};writeFileSync(outfile,JSON.stringify(out)+'\n');console.log(JSON.stringify({direct:kill.length,total,proved,eligible,barred}));

