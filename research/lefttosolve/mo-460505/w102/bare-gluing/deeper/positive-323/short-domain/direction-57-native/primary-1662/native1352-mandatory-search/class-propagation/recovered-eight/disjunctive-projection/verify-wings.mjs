import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import zlib from 'node:zlib';
import crypto from 'node:crypto';
import assert from 'node:assert/strict';
const here=path.dirname(fileURLToPath(import.meta.url));
const read=n=>JSON.parse(fs.readFileSync(path.join(here,n)));
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
const N=2187, ternary=Array.from({length:N},(_,x)=>Array.from({length:7},(_,i)=>Math.floor(x/3**i)%3));
function lin(a,b,x,y){return ternary[a].reduce((s,c,i)=>s+3**i*((x*c+y*ternary[b][i]+6)%3),0);}
const opp=a=>lin(a,0,-1,0), rep=a=>Math.min(a,opp(a));
function line(k){const d=Math.floor(k/N),t=k%N;if(!t)return {d,t,arms:[d],support:[d]};const proj=new Set;
 for(let i=0;i<3;i++)for(let j=0;j<3;j++){const z=lin(d,t,i,j);if(z)proj.add(rep(z));}
 assert.equal(proj.size,4);const support=[...proj],arms=support.filter(z=>z!==rep(t));assert.equal(Math.min(...arms),d);return {d,t,arms,support};}
const sf=read('wing-short.json'),lf=read('wing-long.json'),wing=new Map;
const short=Buffer.from(sf.raw_records_base64,'base64');assert.equal(sha(short),sf.raw_sha256);
for(let o=0;o<short.length;o+=23){const key=short.readUInt32LE(o),v=[13,15,17,19].map(i=>short.readUInt16LE(o+i)*N);wing.set(key,new Set(v));}
const long=Buffer.from(lf.records_base64,'base64');assert.equal(sha(long),lf.raw_sha256);
for(let o=0;o<long.length;o+=18)wing.get(long.readUInt32LE(o)).add(long.readUInt32LE(o+4));
const cert=read('wings-qualified.json'),prev=read('logic-qualified.json'),before=zlib.inflateSync(Buffer.from(prev.mask_zlib_base64,'base64'));assert.equal(sha(before),cert.before);
const boundary=read('15-native-boundary.json'),ids=boundary.alternatives.map(r=>r.id).sort((a,b)=>a-b),rows=new Map(boundary.alternatives.map(r=>[r.id,new Map(r.cells)])),fixed=new Map(boundary.condition.cells);
const bare=fs.readFileSync(path.join(here,'../classes/bare.txt'));assert.equal(sha(bare),'797a5b8dc1c18e8e1ac22ce166a7af2da9c6c9d0099c206edc2f0452c1c02635');
const native=new Map(bare.toString().trim().split(/\n/).map(l=>l.trim().split(/\s+/).map(Number)));
const raw=zlib.inflateSync(Buffer.from(cert.records_zlib_base64,'base64'));assert.equal(sha(raw),cert.records_sha256);
const cases=JSON.parse(raw),seen=new Set,counts={},result=Buffer.from(before);
for(const record of cases){const seed=record.seed;assert(!seen.has(seed));seen.add(seed);
 const reached=new Set([seed]);for(const [a,b]of record.arrows){assert(reached.has(a)&&wing.get(a)?.has(b));reached.add(b);}
 const given=[...reached].map(line);assert.deepEqual(record.branches.map(b=>b[0]).sort((a,b)=>a-b),ids);
 for(const [id,w] of record.branches){const row=rows.get(id),kind=w[0];
  counts[kind]=(counts[kind]||0)+1;const table=new Map;for(const [d,t] of [...native,...fixed,...row,...given.flatMap(a=>a.arms.map(d=>[d,a.t]))]){if(!table.has(d))table.set(d,new Set);table.get(d).add(t);}
  if(kind==='cap'){const [,x,y,z]=w;assert(new Set([x,y,z]).size===3&&[x,y,z].every(d=>table.get(d)?.has(0)));assert([rep(lin(x,y,1,1)),rep(lin(x,y,1,-1))].includes(z));continue;}
  const k=w[1];assert(reached.has(k));const a=line(k);
  if(kind==='negative'){const [, ,d,t]=w;assert(a.arms.includes(d)&&a.t===t);const j=d*N+t;assert((before[j>>3]>>(j&7))&1);}
  else if(kind==='signed'){const [, ,d,u,t]=w;assert(a.arms.includes(d)&&a.t===t&&u!==t&&table.get(d).has(u));}
  else if(kind==='forced-host'){const [, ,contact,missing,useFixed]=w,h=useFixed?fixed:row;assert(a.t>0&&a.support.includes(contact)&&h.has(contact)&&a.arms.includes(missing)&&h.get(missing)!==a.t);}
  else throw Error('unknown witness');
 }
 const a=line(seed);for(const p of a.arms){const k=p*N+a.t;assert(!((before[k>>3]>>(k&7))&1));result[k>>3]|=1<<(k&7);}
}
assert.equal(cases.length,591);assert.equal(sha(result),cert.mask_sha256);
console.log(JSON.stringify({checked:cases.length,original_native_alternatives:ids.length,physical_checks:cases.length*ids.length,witness_types:counts,input_qualified_mask:cert.before,final_conditional_mask:sha(result),records_sha256:sha(raw)}));
