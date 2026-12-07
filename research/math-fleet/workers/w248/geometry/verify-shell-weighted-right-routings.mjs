import fs from "node:fs";import path from "node:path";import crypto from "node:crypto";import assert from "node:assert/strict";import {fileURLToPath} from "node:url";import {gunzipSync} from "node:zlib";
function verifyPhysicalRoutes(n,j,raw,encoded){
 const [q,projective,sourceCount,extraCount,entries]=encoded,mod=(a,t)=>(a%t+t)%t;
 const id=(v,t)=>v.reduce((a,b)=>t*a+mod(b,t),0),reduced=v=>projective?Math.min(id(v,q),id(v.map(a=>-a),q)):id(v,q);
 const marked=([a,b,c,d],k)=>[[a,b,c,d],[a,a+b,c,c+d],[a,b-a,c,d-c],[b,-a,d,-c],[-b,a,-d,c]][k].map(z=>mod(z,n));
 const X=raw.filter(r=>r[0]>=j).map(r=>r.slice(1)),B=raw.filter(r=>r[0]===j).map(r=>r.slice(1));
 const map=new Map(entries),U=new Set(X.map(x=>id(x,n))),shell=new Set(B.map(reduced)),used=new Set;
 const representatives=new Map(X.map(v=>[reduced(v),v]));
 if(map.size!==sourceCount||shell.size!==extraCount||map.size!==representatives.size)throw Error("wrong mapped support");
 for(const [code,x] of representatives){const z=map.get(code);if(!z||z.length!==1+Number(shell.has(code)))throw Error("wrong demand");
  for(const m of z){if(m<0||m>=(projective?4:5))throw Error("invalid move");const y=reduced(marked(x,m));if(used.has(y))throw Error("repeated target");used.add(y);}
 }
 let occupied=new Set,paths={},outside=new Set;
 for(const x of B){let y=marked(x,map.get(reduced(x))[1]),steps=1,key=id(y,n);
  while(U.has(key)){
   if(occupied.has(key))throw Error("augmenting trace intersects");occupied.add(key);
   y=marked(y,map.get(reduced(y))[0]);key=id(y,n);steps++;
  }
  if(outside.has(key))throw Error("repeated physical predecessor");outside.add(key);paths[steps]=(paths[steps]??0)+1;
 }
 return {n,j,physical:X.length,sources:B.length,q,projective:!!projective,sourceCount,extraCount,distinctPredecessors:outside.size,histogram:paths};
}
const d=path.dirname(fileURLToPath(import.meta.url)),packet=JSON.parse(fs.readFileSync(path.join(d,"shell-weighted-right-assignments.json"),"utf8"));
for(const n of [1035,1105]){
 const f=JSON.parse(fs.readFileSync(path.join(d,"../enumeration/row-fiber","upper-"+n+".json"),"utf8")),raw=gunzipSync(Buffer.from(f.gzip_base64,"base64"));
 assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),packet.inputs[n]);const r=JSON.parse(raw);assert.equal(r.n,n);
 for(let j=r.j;j<r.rank.length;j++)assert.equal(r.selected.filter(z=>z[0]===j).length,r.rank[j]);
 for(const [m,j,s,h,marks] of packet.cases.filter(z=>z[0]===n)){
  assert.equal(n%marks[0],0);const got=verifyPhysicalRoutes(n,j,r.selected,marks);
  assert.equal(got.physical,s);assert.equal(got.sources,h);assert.deepEqual(got,packet.replay.find(z=>z.n===n&&z.j===j));console.log(JSON.stringify(got));
 }
}