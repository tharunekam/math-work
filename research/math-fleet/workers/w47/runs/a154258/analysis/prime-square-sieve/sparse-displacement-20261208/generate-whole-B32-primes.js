"use strict";
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const {generatePratt} = require("./generate-shell-pratt.js");
const {generate} = require("../../../six-spoke-shearer/reconstructed-inputs/affine-primality/generate-lean-links.js");

function normalizedRoot(cert,stepsLimit=Infinity) {
 const links=[];let current=String(cert.prime);
 for(const [N,T,S,A,P] of cert.steps){
  const n=BigInt(N),t=BigInt(T),s=BigInt(S),a=BigInt(A),[x,y]=P.map(BigInt);
  const mod=x=>(x%n+n)%n;
  if(String(n)!==current)throw Error("discontinuous");if (s<=0n || (n+1n-t)%s!==0n) throw Error("invalid cofactor");
  const q=(n+1n-t)/s;
  if((q-1n)**2n<=4n*n||links.length===stepsLimit)break;
  function inv(v){let r=n,u=mod(v),c=0n,d=1n;while(u){const k=r/u;[r,u]=[u,r%u];[c,d]=[d,c-k*d]}if(r!==1n)throw Error("noninvertible");return mod(c)}
  function plus(l,r){if(!l)return r;if(!r)return l;const [x1,y1]=l,[x2,y2]=r;if(x1===x2&&mod(y1+y2)===0n)return null;const u=x1===x2?mod((3n*x1*x1+a)*inv(2n*y1)):mod((y2-y1)*inv(x2-x1));const x3=mod(u*u-x1-x2);return [x3,mod(u*(x1-x3)-y1)]}
  let point=null;for(const bit of s.toString(2)){point=plus(point,point);if(bit==="1")point=plus(point,[x,y])}if(!point)throw Error("zero cofactor point");
  const b=mod(y*y-x*x*x-a*x);
  links.push(Object.fromEntries(Object.entries({n,q,a:mod(a),b,x:point[0],y:point[1]}).map(([k,v])=>[k,String(v)])));current=String(q)
 }
 return {prime:String(cert.prime),leaf:current,links};
}

function emitPrime(manifest, record, emit) {
  const id=record.index, meta=manifest.roots[id];
  if (!meta || meta.index!==id || meta.prime!==record.prime || meta.pari_links!==record.steps.length)
    throw Error("wrong input record " + id);
  const prefix="Shell32Prime"+String(id).padStart(4,"0");
  const norm=normalizedRoot(record);
  if (norm.leaf!==meta.pratt_base || norm.links.length!==meta.retained_elliptic_links || !norm.links.length)
    throw Error("inconsistent elementary endpoint " + id);
  const prattName=prefix+"Pratt";
  const proof=generatePratt(manifest,norm.leaf,prattName);
  let body="import Mathlib\nimport KernelPratt\nimport ElementaryECReplay\n\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\n\n";
  body+=proof.source.slice(proof.source.indexOf("namespace A154258."))+"\n";
  const info=generate(norm,(name,s)=>{
    const start=s.indexOf("namespace A154258.");
    if(start<0)throw Error("missing proof namespace");
    s=s.slice(start);
    if(name===prefix+"Base.lean") {
      const old=":= by norm_num1";
      if(!s.includes(old))throw Error("unexpected base theorem");
      s=s.replace(old,":= A154258."+prattName+".certified");
    }
    body+=s+"\n";
  },prefix);
  if (info.finalTheorem!=="A154258."+prefix+".step"+String(norm.links.length).padStart(3,"0"))throw Error("wrong final theorem");
  const digest=crypto.createHash("sha256").update(body).digest("hex");
  emit(prefix+"Checked.lean",body);
  return {index:id,prime:meta.prime,pratt_base:norm.leaf,pratt_nodes:proof.nodes,links:norm.links.length,
    affine_inverses:info.inverseCount,bytes:Buffer.byteLength(body),sha256:digest,declaration:info.finalTheorem};
}

function emitBlock(manifest, block, bytes, emit) {
  if(crypto.createHash("sha256").update(bytes).digest("hex")!==manifest.input_hashes[block])throw Error("wrong block digest "+block);
  const rows=JSON.parse(bytes);
  const expected=manifest.roots.filter(r=>r.block===block).map(r=>r.index);
  if(JSON.stringify(rows.map(r=>r.index).sort((a,b)=>a-b))!==JSON.stringify(expected))throw Error("wrong block indices "+block);
  return rows.map(r=>emitPrime(manifest,r,emit));
}

if(require.main===module) {
  const [manifestFile,blockDir,first,last,out]=process.argv.slice(2);
  const manifest=JSON.parse(fs.readFileSync(manifestFile));
  if(!/^\d+$/.test(first)||!/^\d+$/.test(last)||+first>+last||+last>=90||!out)throw Error("expected manifest block-directory first last output-directory");
  fs.mkdirSync(out,{recursive:true});
  const audit=[];
  const emit=(name,s)=>{if(!process.env.SHELL32_DIGEST_ONLY)fs.writeFileSync(path.join(out,name),s)};
  for(let k=+first;k<=+last;k++) {
    const name="block-"+String(k).padStart(3,"0")+".json";
    const entries=emitBlock(manifest,name,fs.readFileSync(path.join(blockDir,name)),emit);
    audit.push(...entries);
    fs.writeFileSync(path.join(out,"generated-"+String(k).padStart(3,"0")+".json"),JSON.stringify(entries,null,2)+"\n");
    console.log(name,entries.length,entries.reduce((s,v)=>s+v.links,0),flush());
  }
  function flush(){return audit.length+" checked";}
}
module.exports={normalizedRoot,emitPrime,emitBlock};
