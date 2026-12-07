"use strict";
function digest(str,mode) {
 const utf8=unescape(encodeURIComponent(str)),data=Array.from(utf8,v=>v.charCodeAt(0)),bits=data.length*8;
 data.push(128);while(data.length%64!==56)data.push(0);for(let j=7;j>=0;j--)data.push(Math.floor(bits/(256**j))%256);
 const sha1=mode==="sha1";let a=sha1?[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]:[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const rot=(v,n)=>(v>>>n)|(v<<(32-n));
 for(let pos=0;pos<data.length;pos+=64){
 const w=[];for(let j=0;j<16;j++){const p=pos+4*j;w.push((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3]);}
 let y=a.slice();
 if(sha1){for(let j=0;j<80;j++){if(j>=16)w.push(rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],31));const [A,B,C,D,E]=y;
 const f=j<20?(B&C)|(~B&D):j<40?B^C^D:j<60?(B&C)|(B&D)|(C&D):B^C^D;
 const k=[0x5a827999,0x6ed9eba1,0x8f1bbcdc,0xca62c1d6][Math.floor(j/20)];
 y=[(rot(A,27)+f+E+k+w[j])|0,A,rot(B,2),C,D];}}
 else{for(let j=0;j<64;j++){if(j>=16){const x=w[j-15],z=w[j-2];w.push((w[j-16]+(rot(x,7)^rot(x,18)^(x>>>3))+w[j-7]+(rot(z,17)^rot(z,19)^(z>>>10)))|0);}
 const [A,B,C,D,E,F,G,H]=y,t1=(H+(rot(E,6)^rot(E,11)^rot(E,25))+((E&F)^(~E&G))+K[j]+w[j])|0,t2=((rot(A,2)^rot(A,13)^rot(A,22))+((A&B)^(A&C)^(B&C)))|0;y=[(t1+t2)|0,A,B,C,(D+t1)|0,E,F,G];}}
 a=a.map((v,j)=>(v+y[j])|0);
 }return a.map(v=>(v>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s){return digest("blob "+unescape(encodeURIComponent(s)).length+"\0"+s,"sha1");}
function loadAudit(input){
 const files=input.files,cache={};
 for(const [k,want] of Object.entries(input.sourceGitBlobs))if(gitBlob(files[k])!==want)throw Error("source digest "+k);
 function normalize(p){const a=[];for(const s of p.split("/")){if(s==="..")a.pop();else if(s&&s!==".")a.push(s);}return a.join("/");}
 function file(k){k=normalize(k);if(!(k in files))throw Error("packed file "+k);return files[k];}
 const path={resolve:(...xs)=>normalize(xs.join("/")),join:(...xs)=>normalize(xs.join("/"))};
 const fs={readFileSync:file},crypto={createHash(method){if(method!=="sha256")throw Error(method);let text="";return {update(s){text+=s;return this;},digest(fmt){if(fmt!=="hex")throw Error(fmt);return digest(text,"sha256");}};}};
 function open(name){
 const k=[name,name+".js",name+".json",name+".cjs"].find(s=>s in files);if(!k)throw Error("packed module "+name);
 if(cache[k])return cache[k].exports;const m={exports:{}};cache[k]=m;if(k.endsWith(".json"))return m.exports=JSON.parse(file(k));
 const dir=k.slice(0,k.lastIndexOf("/")+1);function req(x){if(x==="fs"||x==="node:fs")return fs;if(x==="path"||x==="node:path")return path;if(x==="crypto"||x==="node:crypto")return crypto;return open(normalize(x.startsWith(".")?dir+x:x));}
 const s=file(k)+(k==="drivers/tagged.cjs"?"\nmodule.exports.one=one;":"");
 Function("module","require","__dirname",s)(m,req,dir.slice(0,-1));return m.exports;
 }
 const dir="research-notes/asymptotic/";
 function verifyTagged(first=120,last=169){if(!Number.isInteger(first)||!Number.isInteger(last)||first<120||last>169||first>last)throw Error("tagged range");
 const e=open("drivers/tagged.cjs"),req=id=>open(dir+id);if(first===120&&last===169)return e.verify(dir);
 const refs=[...req("natural-omitted-tagged-100-124.json").rows,...req("natural-omitted-tagged-125-169.json").rows],rows=[];
 for(const ref of refs.filter(r=>r.order>=first&&r.order<=last)){const z=e.one(ref.order,ref,req);if(JSON.stringify(z.a)!==JSON.stringify(ref))throw Error("tagged record "+z.n);rows.push({order:z.n,traceLower:z.lower,traceUpper:z.upper,naturalFloorHundredths:z.h,entryMomentUpperBillionths:z.entry,...z.a});}return {orders:[first,last],originalTupleEquality:true,rows};}
 function verifyDense(first=100,last=119){if(!Number.isInteger(first)||!Number.isInteger(last)||first<100||last>119||first>last)throw Error("dense range");return open("drivers/dense.cjs").verify("",first,last);}
 return {open,verifyTagged,verifyDense};
}
function run(input,n){
 const {open}=loadAudit(input),dir="research-notes/asymptotic/",api=open(dir+"cutoff-"+n+".js"),profile=open(dir+"natural-profile/profile.json");
 let out;if(n===100||n===110){const rec=open(dir+"cutoff-"+n+"-full-lag-cache.json"),summary=open("arithmetic/dense-lag-summary-"+n+"-"+(n+9)+".json");out=api.verify(profile,rec,summary,()=>{throw Error("missing full lag");});}else out=api.verify(profile);
 return JSON.parse(JSON.stringify(out,(_,v)=>typeof v==="bigint"?String(v):v));
}
module.exports={run,digest,gitBlob};
if(typeof require!=="undefined"&&require.main===module){const input=JSON.parse(require("node:fs").readFileSync(process.argv[2],"utf8"));console.log(JSON.stringify(run(input,Number(process.argv[3])),null,2));}
