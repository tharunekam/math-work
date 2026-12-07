import fs from "node:fs";
import path from "node:path";
import crypto from "node:crypto";
import {gunzipSync} from "node:zlib";
import {fileURLToPath} from "node:url";
import assert from "node:assert/strict";

// The immutable input layout appears alongside the seven source hashes in the report.
const here=path.dirname(fileURLToPath(import.meta.url));
const input=process.argv[2]??path.resolve(here,"../enumeration/row-fiber");
const report=JSON.parse(fs.readFileSync(path.join(here,"parabolic-propagation-results.json"),"utf8"));
const cert=JSON.parse(fs.readFileSync(path.join(here,"n1105-third-rank-words.json"),"utf8"));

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

function evalWord(n,letters){
  let [a,b,c,d]=[1,0,0,1];const mod=x=>(x%n+n)%n;
  for(const ch of letters){
    if(ch==="T"){b=mod(b+a);d=mod(d+c)}
    else if(ch==="t"){b=mod(b-a);d=mod(d-c)}
    else if(ch==="S"){[a,b,c,d]=[b,mod(-a),d,mod(-c)]}
    else if(ch==="s"){[a,b,c,d]=[mod(-b),a,mod(-d),c]}
    else throw Error("unknown mark "+ch);
  }
  return [a,b,c,d];
}

let index=0;const totals=[0,0,0,0];
for(const [file,sha] of Object.entries(report.inputs)){
  const packet=JSON.parse(fs.readFileSync(path.join(input,file),"utf8"));
  const raw=gunzipSync(Buffer.from(packet.gzip_base64,"base64"));
  assert.equal(crypto.createHash("sha256").update(raw).digest("hex"),sha);assert.equal(packet.sha256,sha);
  for(const l of raw.toString("utf8").trimEnd().split("\n")){
    const a=JSON.parse(l),n=a.n,H=a.signed,D=H.length-1;
    assert.equal(n,1025+index);
    const {stats,third,enc}=parabolicTail({n,H,D,R:a.translation_distances,V:a.rotated_translation_distances,F:a.terminal},4);
    const row=[n];
    for(const s of stats){
      let lower=Math.max(s.explicit,s.bound);
      if(n===1035 && s.step===2){
        // Published signed superlevel theorem, valid for every n>=4 if this upper tail has size at most 31.
        const tail=H.slice(D-1).reduce((a,b)=>a+b,0);assert.equal(tail,26);
        lower=Math.max(lower,s.deeper);
      }
      if(n===1105 && s.step===3){
        const found=new Set();
        for(const [matrix,w] of cert.words){assert.equal(w.length,D-3);assert.deepEqual(evalWord(n,w),matrix);
          const key=enc(...matrix);assert(third.has(key));found.add(key);}
        assert.equal(found.size,34);lower=Math.max(lower,found.size);
      }
      assert(lower<=s.actual);if(lower>=s.deeper)totals[s.step-1]++;
      row.push([s.deeper,s.actual,s.locations,s.explicit,s.bound,lower]);
    }
    assert.deepEqual(row,report.rows[index]);index++;
  }
}
assert.equal(index,176);assert.deepEqual(totals,report.with_supplements);
console.log(JSON.stringify({levels:index,consecutive:totals}));
