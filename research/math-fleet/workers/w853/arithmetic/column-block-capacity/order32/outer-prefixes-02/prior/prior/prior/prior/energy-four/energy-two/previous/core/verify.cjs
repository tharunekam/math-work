"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),zlib=require("node:zlib");
const api=require("./loader")(require("./stock-inputs.json")),spec=require("./manifest.json");
const criterion=require("./budget-gibbs"),prices=require("./energy-score"),first=require("./all-first-minors");
const energy=api.get("./prefix-minimum-energy"),block=api.get("./four-block-certificate"),sparse=api.get("./sparse-inner-minors");
const natural=api.get("./natural-normalized-21-169.json").rows.find(r=>r.order===32).permanent;
assert.equal(api.energy.find(r=>r.n===32).finalThreshold,186);
const fact=[1n];for(let i=1;i<=31;i++)fact.push(BigInt(i)*fact[i-1]);
function placed(p){let f=Array(32).fill(0);p.forEach((d,i)=>f[d]=i+1);return f;}
function read(fn){return JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(path.join(__dirname,fn),"utf8"),"base64")));}
function regular(prefix,filename){const z=read(filename);assert.deepEqual(z.p.fixedPrefix,prefix);assert.equal(z.p.n,32);const r=api.check(z.p);assert.deepEqual(r,z.r);return {z,r};}
const extra=regular([6,1],"row-6-1.json.gz.b64");assert.equal(extra.r.strict,String(fact[29]));assert.equal(extra.r.identity,"0");assert.equal(extra.r.open,"0");
let output=[];
for(const fam of spec.families){
 const pair=fam.pair,bank=require("./"+fam.bank);
 assert.deepEqual(first.allFirstMinors(32,bank.inner),bank);assert.equal(String(sparse.minor(32,bank.inner)),bank.permanent);
 const kernel=criterion.kernel(api,prices,[bank]);let strict=0n,high=0,archives=0,leaves=0,extraTerminals=0;
 function audit(p,mixed){
  if(energy.certified(placed(p),api.energy)){high++;strict+=fact[31-p.length];return;}
  const file=spec.parcels[p.join(",")];assert(file,"no archive for "+p.join(","));
  let z,r;if(!mixed){({z,r}=regular(p,file));}else{z=read(file);assert.deepEqual(z.referenceInners,[bank.inner]);assert.deepEqual(z.p.fixedPrefix,p);assert.equal(z.p.n,32);r=kernel.check(z.p);assert.deepEqual(r,z.r);}
  assert.equal(z.p.analyticEnergy,"reflection-scale-panel");assert.equal(r.identity,"0");archives++;leaves+=r.leaves;
  for(const word of z.p.open){assert.equal(word.length,31);const f=placed(word);
   if(mixed){const v=block.tangent(f,block.columnWeights(f),[8,5,3,3,5,8],natural);assert.equal(v.status,"bound");assert(v.base[0]>v.base[1]);}
   else{let last=31;while(last>0&&f[last]===last)last--;assert(last<=4);assert(sparse.minor(32,f.slice(0,last+1))>BigInt(natural));}
   extraTerminals++;
  }
  assert.equal(r.open,String(z.p.open.length));const t=BigInt(r.strict)+BigInt(z.p.open.length);assert.equal(t,fact[31-p.length]);strict+=t;
 }
 for(let d=1;d<=31;d++)if(!pair.includes(d)){const p=pair.concat(d);if(d!==2)audit(p,false);else for(let k=1;k<=31;k++)if(!p.includes(k))audit(p.concat(k),true);}
 assert.equal(strict,fact[29]);output.push({prefix:pair,strict:String(strict),archives,leaves,high,extraTerminals});
}
assert.deepEqual(output.map(x=>x.extraTerminals),[22,0]);assert.equal(output.reduce((a,b)=>a+b.archives,0),51);
console.log(JSON.stringify({n:32,pairs:output,extra61:extra.r.strict}));