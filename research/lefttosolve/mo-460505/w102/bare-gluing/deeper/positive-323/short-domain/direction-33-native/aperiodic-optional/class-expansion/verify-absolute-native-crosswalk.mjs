import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {inputs} from '../search-optional.mjs';
import {rootedPrior} from './verify-primary-physical-third.mjs';
const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url)));
const sha=b=>createHash('sha256').update(b).digest('hex');
const pop=b=>{let n=0;for(let x of b)while(x){x&=x-1;n++;}return n;};
function independentNativeProjection(g,cat,bank,allowed,initial) {
 const {N,add,sub,rep,opp}=g,out=initial.slice(),marker=new Int16Array(N).fill(-1);
 const sets=Array.from({length:36},()=>new Set()),nativeCounts=Array(36).fill(0);
 cat.specification.forEach((tri,i)=>{
   const points=tri.map((r,j)=>3*cat.rows[r].reduce((n,t)=>n*3+t,0)+(cat.phases[r]+(j===2?1:0))%3);
   const total=add(add(points[0],points[1]),points[2]);
   for(const p of[rep[sub(points[0],points[1])],rep[sub(points[1],points[2])],rep[sub(points[2],points[0])],rep[total]]) {
     if(marker[p]!==-1)throw Error('Intersecting marked data');marker[p]=i;
   }
 });
 for(const h of bank)if(h.support!==19||allowed.has(h.id)) {
   nativeCounts[h.support]++;
   for(const[d,t]of h.cells)sets[h.support].add(d*N+t);
 }
 let considered=0;const witnesses=[];
 for(let d=1;d<N;d++){if(rep[d]!==d)continue;
   for(let t=1;t<N;t++){const q=rep[t];if(q===d)continue;
     const u=rep[add(d,t)],v=rep[sub(d,t)];
     if(Math.min(d,u,v)!==d)continue;
     const relevant=[marker[d],marker[u],marker[v],marker[q]].filter(s=>s>=0);
     if(!relevant.length)continue;
     considered++;
     const missing=relevant.find(s=>![d,u,v].some(ax=>sets[s].has(ax*N+t)));
     if(missing===undefined)continue;
     let n=0;
     for(const ax of[d,u,v]){const j=ax*N+t;if(!(out[j>>3]&(1<<(j&7)))){out[j>>3]|=1<<(j&7);n++;}}
     if(n)witnesses.push([d,t,n]);
   }
 }return {out,considered,witnesses,nativeCounts};
}

const marks=read('./all-marks-after-96.json'),newer=read('./global-636156-native-crosswalk.json');
const status=read('./remaining-after-96.json'),cat=read('../../fixed-host-quotient.json').catalogue;
const absolute=read('../../../../template-bank/joint-independent/global-cap/native-36-after-short-256.json');
const newAbs=inflateSync(Buffer.from(absolute.absolute_increment_zlib_base64,'base64'));
assert.equal(sha(newAbs),absolute.absolute_increment_sha256);
const signed=absolute.signed_domains.map(([s,n,b],i)=>{
 assert.equal(s,i);const buf=Buffer.from(b,'base64');assert.equal(pop(buf),n);return buf;
});
assert.equal(signed.reduce((s,b)=>s+pop(b),0),60041);
const masks=[];
for(const [j,k]of [1660,1664].entries()){
 const E=inputs(k),g={...E.G,D:E.baseDefects,F:3481};
 const {bank,bits}=rootedPrior(k,g),allowed=new Set(status.primary_models[j].unclassified.map(r=>r[1]));
 const first=independentNativeProjection(g,cat,bank,allowed,bits);
 assert.equal(first.considered,marks.signed_orbits_examined);assert.equal(sha(first.out),marks.models[j].hash);
 assert.deepEqual(first.nativeCounts,marks.models[j].native_counts);
 const prior=Uint8Array.from(first.out,(v,i)=>v|newAbs[i]),lost=[],retained=[];
 for(const h of bank){const i=h.id-1;if(signed[h.support][i>>3]&(1<<(i&7)))retained.push(h);else lost.push([h.support,h.id]);}
 assert.deepEqual(lost,newer.models[j].globally_invalid_native);
 const second=independentNativeProjection(g,cat,retained,allowed,prior);
 assert.equal(sha(second.out),newer.models[j].hash);assert.equal(pop(second.out),newer.models[j].final_signed);
 assert.deepEqual(second.nativeCounts,newer.models[j].final_native_counts);masks.push(second.out);
}
const common=Uint8Array.from(masks[0],(n,i)=>n&masks[1][i]);
assert.equal(sha(common),newer.common_sha256);assert.equal(pop(common),newer.common_population);
console.log(JSON.stringify({examined:marks.signed_orbits_examined,common:pop(common),sha256:sha(common)}));
