import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";
import crypto from "node:crypto";
import {gunzipSync} from "node:zlib";
import assert from "node:assert/strict";
import {projectiveMasks} from "./projective-translation-mask-kernel.mjs";
const here=path.dirname(fileURLToPath(import.meta.url)),input=process.argv[2]??path.resolve(here,"../enumeration/row-fiber"),manifest=JSON.parse(fs.readFileSync(path.join(here,"parabolic-propagation-results.json"),"utf8")),claim=JSON.parse(fs.readFileSync(path.join(here,"original-projective-mask-census.json"),"utf8"));
let ix=0,passed=0,odd=0,larger=[];
for(const [name,sha] of Object.entries(manifest.inputs)){
 const env=JSON.parse(fs.readFileSync(path.join(input,name),"utf8")),raw=gunzipSync(Buffer.from(env.gzip_base64,"base64"));assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),sha);
 for(const line of raw.toString("utf8").trimEnd().split("\n")){
  const {n,terminal:F}=JSON.parse(line);let f=n,ps=[];
  for(let p=2;p*p<=f;p++)if(f%p===0){ps.push(p);while(f%p===0)f/=p;}if(f>1)ps.push(f);
  let best=null,min=Infinity;
  for(const p of ps.filter(p=>p>=5)){
   const inv=Array(p).fill(0);inv[1]=1;for(let j=2;j<p;j++)inv[j]=(p-(Math.floor(p/j)*inv[p%j])%p)%p;
   const v=projectiveMasks(p),mats=[...new Map(F.map(z=>{const a=z.map(e=>e%p);return [a.join(),a]})).values()];
   for(let t=0;t<p;t++){
    const vals=new Set;for(const [a,b,c,d] of mats){const den=(c*t+d)%p;vals.add(den?((a*t+b)%p)*inv[den]%p:p);}
    min=Math.min(min,vals.size);if(best&&vals.size>=best.A.length)continue;
    const A=[...vals].sort((a,b)=>a-b);
    if(A.length<=2||(p>=13&&p%4===1&&v.valid(A)))best={p,v:t,A};
    if(best?.A.length===1)break;
   }if(best?.A.length===1)break;
  }
  const rec={n,signed:F.length,min:min===Infinity?null:min,best};assert.deepEqual(rec,claim.rows[ix++]);
  if(best){passed++;if(n%2)odd++;if(best.A.length>2)larger.push(n);}
 }
}
assert.equal(passed,133);assert.equal(odd,61);assert.deepEqual(larger,[1189]);const direct=projectiveMasks(29).audit([0,14,18]);assert.deepEqual(direct,{group:12180,fail:0});
console.log(JSON.stringify({levels:ix,certificates:passed,odd,strictlyBeyondTwo:larger,independentFullLevel29:direct}));
