/* Replay the 7,459 proved signed incompatibilities on both native catalogues.
   Run this module from a math-work checkout containing the pinned objects. */
import assert from 'node:assert/strict';
import { execFileSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { inflateSync } from 'node:zlib';

const inputs = {
  "raw": [
    "29404cd6ed5e1e34980068ddb9c6af26f12ac82e",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/native-59984-physical.json"
  ],
  "ids": [
    "7b6dce6b2f1fa9965d953715f087995325f8e6ca",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/original-native-59490.json"
  ],
  "base": [
    "0bd8dee1e4d903ab70041b57881b8dd5aca2766d",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/template-bank/joint-independent/global-cap/unique-native-gluing/forest-native/carrier-655-634/absolute-signed-665424.json"
  ],
  "pairs2424": [
    "6dff16d554b05c3383f2675e563dfddb9d23e998",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/class-propagation/bare-signed-replay/bare-pairs-2424-index.json"
  ],
  "pairs5035": [
    "ba49fb0158a9145d39e2e4336e6639dcfa014ee2",
    "research/lefttosolve/mo-460505/w102/bare-gluing/deeper/positive-323/short-domain/direction-57-native/primary-1662/native1352-mandatory-search/class-propagation/bare-signed-replay/bare-wave34-fresh-list.json"
  ]
};
function loadInput(name) {
  const [pin, path] = inputs[name];
  return JSON.parse(execFileSync('git', ['show', pin + ':' + path], {maxBuffer: 8<<20}));
}
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
function inflate(data, length) {
  const out = inflateSync(Buffer.from(data, 'base64'));
  assert.equal(out.length, length);
  return new Uint8Array(out);
}

function bank(records,inflate,sha){
 const N=2187,L=3481*N,pack=records.roster,b=inflate(pack.grouped_zlib_base64,pack.grouped_bytes),view=new DataView(b.buffer,b.byteOffset,b.byteLength),negative=new Uint16Array(N);
 for(let i=1;i<N;i++)negative[i]=(3-i%3)%3+3*negative[Math.floor(i/3)];let i=0;const byte=()=>b[i++],word=()=>{let n=view.getUint16(i,true);i+=2;return n;},long=()=>{let n=view.getUint32(i,true);i+=4;return n;},groups=[];
 for(let s=0;s<36;s++){if(byte()!==s)throw Error('support mismatch');const gs=word(),g=[];for(let h=0;h<gs;h++){let axes=Array.from({length:13},word),rows=word();for(let r=0;r<rows;r++){let id=word(),totals=[0,...Array.from({length:3},()=>{let tag=byte(),a=axes[tag&15];return tag&16?negative[a]:a;})],codes=long(),signs=axes.map((d,k)=>[d,totals[(codes>>>(2*k))&3]]);let cells=totals.slice(1).map(t=>N*Math.min(...signs.filter(x=>x[1]===t).map(x=>x[0]))+t).concat(signs.filter(x=>!x[1]).map(x=>N*x[0]));g.push({s,id,signs,cells});}}groups.push(g);}if(i!==b.length)throw Error('native file length');
if(sha(b)!==pack.grouped_sha256)throw Error('native roster hash mismatch');return groups;}
function coordinateTables(){
 const N=2187,add=new Uint16Array(N*N),neg=new Uint16Array(N);for(let x=0;x<N;x++){neg[x]=(3-x%3)%3+3*neg[Math.floor(x/3)];for(let y=0;y<N;y++)add[x*N+y]=(x+y)%3+3*add[Math.floor(x/3)*N+Math.floor(y/3)];}
 const plus=(x,y)=>add[x*N+y],minus=(x,y)=>plus(x,neg[y]),projective=x=>Math.min(x,neg[x]),key=(x,y,z)=>N*Math.min(projective(minus(x,y)),projective(minus(y,z)),projective(minus(z,x)))+plus(x,plus(y,z));
 return {add,neg,plus,minus,projective,key};
}

function propagatePairs(original,ctx,ids,absolute,pairs){
 const N=2187;const positive=(a,k)=>(a[k>>>3]&(1<<(k&7)))!==0;
 const reject=k=>{let d=Math.floor(k/N),t=k%N;let h=[d,ctx.projective(ctx.plus(d,t)),ctx.projective(ctx.minus(d,t))];if(t===0||Math.min(...h)!==d||new Set(h).size!==3)throw Error('invalid long family');for(let a of h){let j=N*a+t;absolute[j>>>3]|=1<<(j&7);}return h.sort((a,b)=>a-b)};
 const neigh=new Map;for(let [u,v] of pairs){if(!(u<v))throw Error('unordered binary');if(!neigh.has(u))neigh.set(u,new Set);neigh.get(u).add(v);}
 const active=original.map((g,s)=>g.filter(r=>positive(ids,s*8192+r.id)));
 const markAxes=original.map(g=>{const l=g[0].cells.filter(k=>k%N&&g.every(r=>r.cells.includes(k)));if(l.length!==1)throw Error('mark incorrect');return g[0].signs.filter(([a,t])=>t===l[0]%N).map(x=>x[0]);});
 const killed=[],literals=active.map(g=>{const w=new Map;for(let r of g)for(let k of r.cells){if(!w.has(k))w.set(k,[]);w.get(k).push(r.id);}return w;});
 for(const [s,rows] of active.entries())for(let r of rows){let pair;for(let k of r.cells){let n=neigh.get(k);if(!n)continue;for(let v of r.cells)if(n.has(v)){pair=[k,v];break}if(pair)break}if(pair){const i=8192*s+r.id;ids[i>>>3]&=~(1<<(i&7));killed.push([s,r.id,pair]);}}
 const waves=[];while(true){let newly=[],lost=[];for(const [s,kv]of literals.entries())for(const [k,origin]of kv){if(k%N===0||positive(absolute,k)||origin.some(i=>positive(ids,8192*s+i)))continue;let d=Math.floor(k/N),t=k%N,span=[d,ctx.projective(ctx.plus(d,t)),ctx.projective(ctx.minus(d,t)),ctx.projective(t)],u=markAxes[s].filter(x=>span.includes(x));if(!u.length)continue;const arms=reject(k);newly.push({key:k,mark:s,initial:origin.slice().sort((a,b)=>a-b),common_nonshort:u,arms});}
 for(const [s,rows]of active.entries())for(let r of rows){const i=8192*s+r.id;if(!positive(ids,i))continue;const k=r.cells.find(k=>positive(absolute,k));if(k!==undefined){ids[i>>>3]&=~(1<<(i&7));lost.push([s,r.id,k]);}}
 if(newly.length||lost.length)waves.push({last_carriers:newly,lost});if(!lost.length)break;}
 return{killed,waves};
}

const groups = bank({roster: loadInput('raw')}, inflate, sha);
const geo = coordinateTables();
const native = loadInput('ids'), signed = loadInput('base');
const idMask = inflate(native.native_zlib_base64, 36864);
const signedMask = inflate(signed.bitmask_zlib_base64, 597872);
assert.equal(sha(idMask), native.native_sha256);
assert.equal(sha(signedMask), signed.bitmask_sha256);
const results = [];
for (const [name, expectedCount, expectedRows, expectedHash] of [
  ['pairs2424', 2424, 20, '90c6d69c39626eb029aed7f767e438283bc8f08c6e30fb2d00f5cb398283734b'],
  ['pairs5035', 5035, 16, '071cfb80dee9d21c46c4a5e7a856fcd3e5ff1e3a52705a4c97a53b7d2302d7ca']
]) {
  const pairs = loadInput(name).pairs;
  assert.equal(pairs.length, expectedCount);
  const result = propagatePairs(groups, geo, idMask, signedMask, pairs);
  assert.equal(result.killed.length, expectedRows);
  assert.equal(sha(idMask), expectedHash);
  assert.equal(sha(signedMask), '827803bdfc58c6df469a1ccefe047f50bd213eedff6a58edb0cf09a81522f6b1');
  results.push({name, ...result});
}
console.log(JSON.stringify(results));
