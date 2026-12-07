import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {fileURLToPath} from "node:url";
import {gunzipSync} from "node:zlib";
import assert from "node:assert/strict";
function parabolicTail(r,depth){
 const {n,D,H,R,V,F}=r,m=x=>(x%n+n)%n;
 const enc=(a,b,c,d)=>(((a*n+b)*n+c)*n+d),dec=z=>{let d=z%n;z=Math.floor(z/n);let c=z%n;z=Math.floor(z/n);return [Math.floor(z/n),z%n,c,d]};
 const moves=([a,b,c,d])=>[[a,m(a+b),c,m(c+d)],[a,m(b-a),c,m(d-c)],[b,m(-a),d,m(-c)],[m(-b),a,m(-d),c],[m(a+c),m(b+d),c,d],[m(a-c),m(b-d),c,d],[m(-c),m(-d),a,b],[c,d,m(-a),m(-b)]];
 const seeds=Array.from({length:depth+1},()=>new Set);
 function seed(v,h){const j=D-h;if(j<0)throw Error("bad length");if(j<=depth)seeds[j].add(enc(...v.map(m)));}
 for(let k=0;k<n;k++){
   seed([1,k,0,1],R[k]);seed([-1,-k,0,-1],1+V[k]);
   for(const e of [-1,1]){seed([0,-e,e,e*k],V[k]);seed([e*k,-e,e,0],V[k]);}
 }
 const Z=F.map(x=>enc(...x));const T=new Set(Z);for(const z of seeds[0])if(!T.has(z))throw Error("terminal mismatch");
 const known=[T],stats=[];for(let j=1;j<=depth;j++){
   const U=new Set(seeds[j]);
   for(const z of known[j-1]){if(n%2)U.add(z);for(const x of moves(dec(z)))U.add(enc(...x));}
   known.push(U);let block=0;for(let i=0;i<j;i++)if(n%2||i%2===j%2)block+=H[D-i];
   const bound=Math.max(0,U.size-block);if(bound>H[D-j])throw Error("bad "+[n,j,bound,H[D-j]]);
   stats.push({step:j,locations:U.size,explicit:seeds[j].size,bound,deeper:H[D-j+1],actual:H[D-j]});
 }
 return {n,stats,third:depth>=3?known[3]:new Set,enc};
}
const here=path.dirname(fileURLToPath(import.meta.url)),source=JSON.parse(fs.readFileSync(path.join(here,"parabolic-propagation-results.json"),"utf8")),claimed=JSON.parse(fs.readFileSync(path.join(here,"borel-census/sixth-parabolic-base.json"),"utf8")),dir=process.argv[2]??path.resolve(here,"../enumeration/row-fiber");
let i=0,pass=0;
for(const [name,sha] of Object.entries(source.inputs)){
 const raw=gunzipSync(Buffer.from(JSON.parse(fs.readFileSync(path.join(dir,name),"utf8")).gzip_base64,"base64"));assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),sha);
 for(const line of raw.toString("utf8").trimEnd().split("\n")){
  const a=JSON.parse(line),n=a.n,H=a.signed,D=H.length-1,r=parabolicTail({n,H,D,R:a.translation_distances,V:a.rotated_translation_distances,F:a.terminal},6).stats[5],bound=Math.max(r.explicit,r.bound);
  assert.deepEqual([n,D,bound,r.deeper,r.actual],claimed.rows[i++]);if(bound>=r.deeper)pass++;
 }
}
assert.equal(i,176);assert.equal(pass,68);console.log(JSON.stringify({levels:i,sixth:pass}));
