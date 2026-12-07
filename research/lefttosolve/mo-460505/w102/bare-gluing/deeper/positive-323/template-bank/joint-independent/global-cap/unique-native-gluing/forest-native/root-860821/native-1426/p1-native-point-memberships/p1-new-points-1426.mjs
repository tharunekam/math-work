import fs from 'node:fs';import crypto from 'node:crypto';import zlib from 'node:zlib';import assert from 'node:assert/strict';
const N=2187,M=3481,V=M*N,marked=2,rootdir=process.argv[2];const P=fs.readFileSync(rootdir+'/flags.bin'),kb=fs.readFileSync(rootdir+'/classes.bin'),allSigns=JSON.parse(fs.readFileSync(rootdir+'/signs.dat'));
const sha=b=>crypto.createHash('sha256').update(b).digest('hex');
assert.equal(sha(P),'061e0a9d293aec84b640dc43a7e60647198c8ab91e79ad135e1bde98f1feb45b');assert.equal(sha(kb),'7c228a945a1cae565300a49f2d88ada045ec575f67d2f7db7718b8cf01273b8b');
const K=new Uint32Array(kb.buffer,kb.byteOffset,V),R=new Int16Array(N).fill(-1);for(let[d,t]of allSigns)R[d]=t;assert.equal(allSigns.length,119);
const signedDoc=JSON.parse(fs.readFileSync('native1426-cumulative.json')),mask=zlib.inflateSync(Buffer.from(signedDoc.bitmask_zlib_base64,'base64'));assert.equal(sha(mask),signedDoc.bitmask_sha256);
const prev=new Int32Array(V).fill(-1),heads=new Int32Array(V).fill(-1),original=Array.from({length:M},()=>[]);for(let i=0;i<V;i++){prev[i]=heads[K[i]];heads[K[i]]=i;if(P[i]===1)original[Math.floor(i/N)].push(i%N);}
const plus=new Uint16Array(N*N),neg=new Uint16Array(N),diff=new Uint16Array(N*N);
for(let x=1;x<N;x++)neg[x]=3*neg[Math.floor(x/3)]+(3-x%3)%3;
for(let x=0;x<N;x++)for(let y=0;y<N;y++)plus[N*x+y]=3*plus[Math.floor(x/3)*N+Math.floor(y/3)]+(x%3+y%3)%3;
for(let x=0;x<N;x++)for(let y=0;y<N;y++){let a=plus[N*x+neg[y]];diff[N*x+y]=Math.min(a,neg[a]);}
const sum=(x,y)=>plus[x*N+y],minus=(x,y)=>plus[x*N+neg[y]],difference=(x,y)=>diff[x*N+y];
function period(pp){
 const set=new Set(pp),T=new Map;
 for(const a of pp)for(const b of pp)if(a!==b){const d=minus(a,b);if(!T.has(d))T.set(d,[]);T.get(d).push(a);}
 for(const [d,q] of T){if(q.length<3)continue;let reason;
   if(q.length>=4)reason=['four'];else{const[x,y,z]=q,r=difference(x,y),t=sum(x,sum(y,z)),k=N*r+t;if(R[r]>=0&&R[r]!==t)reason=['signed',r,t,R[r]];else if(mask[k>>>3]&(1<<(k%8)))reason=['forbidden',r,t];}
   if(reason){const p=q.slice(0,4),coordinates=[...p,...p.map(y=>minus(y,d))].map(z=>marked*N+z);return ['aperiodic',d,p,reason,coordinates];}
 }
}
const stamp=new Int32Array(V);let generation=0;
function one(v0){generation++;let queue=[],added=new Map,trace=new Map,term=null;const seen=v=>P[v]===1||stamp[v]===generation;
 function place(v,why){if(term||seen(v))return;trace.set(v,why);if(P[v]===2){term=['exterior',v];return;}stamp[v]=generation;queue.push(v);const m=Math.floor(v/N);if(!added.has(m))added.set(m,[]);const delta=added.get(m);delta.push(v%N);
  if(original[m].length+delta.length===28){term=['capacity',[...original[m],...delta].map(x=>m*N+x)];return;}
  if(m===marked)term=period([...original[m],...delta])||null;
 }
 function close(v,why){if(term||seen(v))return;place(v,why);for(let w=heads[K[v]];w>=0&&!term;w=prev[w])if(w!==v)place(w,['transfer',v]);}
 close(v0,['hypothesis']);
 for(let i=0;i<queue.length&&!term;i++){const v=queue[i],mark=Math.floor(v/N),x=v%N,off=mark*N;
   function examine(y){if(x===y||term)return;const d=difference(x,y),t=R[d];if(t<0)return;const z=minus(t,sum(x,y));if(seen(off+z))return;assert.equal(R[difference(x,z)],t);assert.equal(R[difference(y,z)],t);close(off+z,['join',v,off+y,d,t]);}
   for(const y of original[mark])examine(y);for(const y of added.get(mark))examine(y);
 }
 if(!term)return {changes:queue.length};
 const need=new Set(term[0]==='exterior'?[term[1]]:term[0]==='capacity'?term[1]:term[4]);let steps=[];
 for(const [v,row]of [...trace].reverse()){if(!need.has(v))continue;need.delete(v);if(row[0]==='hypothesis'){assert.equal(v,v0);need.add(v);continue;}need.add(row[1]);if(row[0]==='join')need.add(row[2]);steps.push([v,...row]);}
 assert.ok(need.has(v0));need.delete(v0);assert.ok([...need].every(v=>P[v]===1));
 return {source:v0,terminal:term,steps:steps.reverse(),established:[...need]};
}
const seen=new Map,starts={inside:[],outside:[],unknown:[]},newcells=[];
for(let x=0;x<N;x++){const v=marked*N+x;starts[['unknown','inside','outside'][P[v]]].push(x);if(P[v])continue;let k=K[v];if(!seen.has(k)){const res=one(v);seen.set(k,res);}if(seen.get(k).terminal)newcells.push(x);}
const results=[...seen].sort((a,b)=>a[0]-b[0]).map(([class_id,r])=>({class_id,...r}));let counts={};for(let r of results)if(r.terminal)counts[r.terminal[0]]=(counts[r.terminal[0]]||0)+1;
const final={condition:'Original specimen 323, donor 7#1426. Only the assumption of the indicated canonical coordinate of marked fragment 2 is varied.',aperiodic_theorem:'413f51d2f84068f96c71d4dbe62a496d223fc3df',status_sha256:sha(P),classes_sha256:sha(kb),signed_sha256:sha(mask),starting_counts:Object.fromEntries(Object.entries(starts).map(([k,v])=>[k,v.length])),unique_tested:seen.size,terminal_counts:counts,new_exteriors:newcells,results};
fs.writeFileSync('p1-1426-new-points.json',JSON.stringify(final)+'\n');console.log(JSON.stringify({starting:final.starting_counts,tested:seen.size,counts,new_exteriors:newcells.length,max_unresolved_change:Math.max(...results.filter(v=>!v.terminal).map(r=>r.changes))}));
