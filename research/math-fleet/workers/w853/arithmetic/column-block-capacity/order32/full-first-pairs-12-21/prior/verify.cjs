"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),zlib=require("node:zlib");
const prior=require("./prior/receipt.json"),old=require("./prior/prior/original-frontier.json").factorialFrontier,
  spec=require("./prior/prior/manifest.json"),ends=require("./prior/prior/endpoints37/rescues.json");
const rows=require("./rows.json"),reused=require("./prior/stock-rows.json"),budget=require("./prior/directed-budget.json"),
  {subtract,contains}=require("./prior/residual"),{lowCounter}=require("./prior/prior/core/low-counter"),
  {countEnergies}=require("./prior/prior/core/energy-histogram");
const api=require("./prior/prior/core/loader")(require("./prior/prior/core/stock-inputs.json")),crit=require("./prior/prior/core/budget-gibbs"),pricing=require("./prior/prior/core/energy-score"),
  sources=[require("./prior/prior/endpoints37/bank-swap12.json"),require("./prior/prior/core/bank-swap23.json"),require("./prior/prior/core/bank-cycle.json")],
  kernels=new Map(),P=api.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent,block=api.get("./four-block-certificate");
const decompress=s=>JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(__dirname+"/"+s,"utf8"),"base64")));
let frontier=old.missing.slice();for(const s of ["123","213"])frontier.push(...decompress("prior/prior/endpoints37/base-"+s+".b64").p.open);
for(const p of [[6,1],[1,3],[3,1],...spec.rows.map(x=>x.prefix),...ends.map(x=>x.prefix),...spec.cylinders,...reused.map(x=>x[0]),...budget.accepted.map(x=>x.p)])frontier=subtract(32,frontier,p);
const oldSet=new Set(frontier.map(p=>p.join())),L=lowCounter(32,184),small=p=>L.prefix(p,184)-L.prefix(p,4),starts=[],retained=[],by=[],newlyOpen=new Map(),used=new Set();
for(const r of rows){
 const key=r.prefix.join();assert(!used.has(key));used.add(key);assert(oldSet.has(key)||newlyOpen.has(key),"fragment must be an outstanding prior leaf");newlyOpen.delete(key);starts.push(r.prefix);
 const z=decompress(r.file);assert.deepEqual(z.p.fixedPrefix,r.prefix);assert.equal(z.p.n,32);assert.equal(z.p.analyticEnergy,"reflection-scale-panel");
 let v;if(z.referenceInners){const key=JSON.stringify(z.referenceInners);if(!kernels.has(key)){const refs=z.referenceInners.map(s=>sources.find(w=>JSON.stringify(s)===JSON.stringify(w.inner)));assert(refs.every(Boolean));kernels.set(key,crit.kernel(api,pricing,refs));}v=kernels.get(key).check(z.p);}else v=api.check(z.p);
 assert.deepEqual(v,z.r);let F=1n;for(let j=2;j<=31-r.prefix.length;j++)F*=BigInt(j);assert.equal(BigInt(v.strict)+BigInt(v.open)+BigInt(v.identity),F);assert.equal(v.identity,"0");
 let rem=0n;for(const p of z.p.open){const amt=small(p);if(amt===0n)continue;let ok=false;
 if(p.length===31){const f=Array(32).fill(0);p.forEach((d,i)=>f[d]=i+1);const g=block.tangent(f,block.columnWeights(f),[8,5,3,3,5,8],P);ok=g.status==="bound"&&g.base[0]>g.base[1];}
 if(!ok){retained.push(p);newlyOpen.set(p.join(),p);rem+=amt;}}
 by.push({prefix:r.prefix,ordinaryProfiles:v.references,leaves:v.leaves,lowBefore:String(small(r.prefix)),retained:String(rem),net:String(small(r.prefix)-rem)});
}
function histogram(prefixes){const h=Array(93).fill(0n);for(let d=1;d<=31;d++){const ps=prefixes.filter(p=>p.length===d);if(!ps.length)continue;const bins=countEnergies(32,184,ps).counts;for(let k=3;k<93;k++)h[k]+=BigInt(bins[k]);}return h;}
const A=histogram(starts),B=histogram(retained),net=A.map((w,k)=>w-B[k]),extra=net.reduce((a,b)=>a+b,0n);assert(net.every(v=>v>=0n));assert.equal(extra,by.reduce((s,x)=>s+BigInt(x.net),0n));
const after=prior.byEnergyOpen.map((v,k)=>BigInt(v)-net[k]);assert(after.every(w=>w>=0n));const remain=after.reduce((a,b)=>a+b,0n);assert.equal(BigInt(prior.lowOpen)-extra,remain);
console.log(JSON.stringify({n:32,prior:"dbf7c555758d22e27fdd93e8952d6453b291fcd2",rows:by,unresolvedFragments:[...newlyOpen.values()],extraStrict:String(extra),lowStrict:String(BigInt(prior.lowStrict)+extra),allStrict:String(BigInt(prior.allStrict)+extra),lowOpen:String(remain),identity:"1",byEnergyOpen:after.map(String)}));