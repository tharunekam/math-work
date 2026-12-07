"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),zlib=require("node:zlib");
const prev=require("./prior/manifest.json"),old=require("./prior/original-frontier.json").factorialFrontier,ends=require("./prior/endpoints37/rescues.json"),saved=require("./prior/splice-receipt.json"),newRows=require("./stock-rows.json"),cheap=require("./directed-budget.json");
const {subtract}=require("./residual"),{lowCounter}=require("./prior/core/low-counter"),{countEnergies}=require("./prior/core/energy-histogram");
const L=lowCounter(32,184),F=require("./prior/core/stock-inputs.json"),api=require("./prior/core/loader")(F),C=require("./prior/core/budget-gibbs"),E=require("./prior/core/energy-score"),bank={swap12:require("./prior/endpoints37/bank-swap12.json"),swap23:require("./prior/core/bank-swap23.json"),cycle:require("./prior/core/bank-cycle.json")};
function packet(name){return JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(__dirname+"/"+name,"utf8"),"base64")));}
let frontier=old.missing.slice();for(const name of ["123","213"])frontier.push(...packet("prior/endpoints37/base-"+name+".b64").p.open);
for(const p of [[6,1],[1,3],[3,1],...prev.rows.map(x=>x.prefix),...ends.map(x=>x.prefix),...prev.cylinders])frontier=subtract(32,frontier,p);
const prevLeaves=new Set(frontier.map(x=>x.join())),covered=new Map();
function cover(p){assert(prevLeaves.has(p.join()),"outside old disjoint frontier");covered.set(p.join(),p);}
const order=["swap12","swap23","cycle"],K=C.kernel(api,E,order.map(s=>bank[s]));assert.deepEqual(cheap.banks,order.map(s=>bank[s].inner));
for(const r of cheap.accepted){const v=K.seek(r.p);assert.deepEqual(v,{budgetReference:r.budgetReference,budgetScore:r.budgetScore});assert(v.budgetScore>0);assert.equal(r.c,String(L.prefix(r.p,184)-L.prefix(r.p,4)));cover(r.p);}
for(const [p,id,rec] of newRows){const z=packet("row-"+p.join("-")+".b64"),r=require("./receipt-"+p.join("-")+".json");assert.equal(r.archive,id);assert.deepEqual(z.p.fixedPrefix,p);assert.equal(z.p.analyticEnergy,"reflection-scale-panel");
const banks=z.referenceInners.map(inner=>Object.values(bank).find(x=>String(x.inner)===String(inner)));assert(banks.every(Boolean));const x=C.kernel(api,E,banks).check(z.p);assert.deepEqual(x,z.r);assert.equal(x.identity,"0");assert.equal(x.open,"0");assert.equal(z.p.open.length,0);let f=1n;for(let j=2;j<=31-p.length;j++)f*=BigInt(j);assert.equal(x.strict,String(f));cover(p);}
const hist=Array(93).fill(0n);let backward=0n;for(const p of covered.values())backward+=L.prefix(p,184)-L.prefix(p,4);
for(let len=0;len<=31;len++){const ps=[...covered.values()].filter(x=>x.length===len);if(ps.length){const a=countEnergies(32,184,ps);for(let k=3;k<=92;k++)hist[k]+=BigInt(a.counts[k]);}}
assert.equal(backward,hist.reduce((a,b)=>a+b,0n));const residual=saved.unresolvedCoefficients.map((x,i)=>BigInt(x)-hist[i]);assert(residual.every(x=>x>=0n));const remain=residual.reduce((a,b)=>a+b,0n);assert.equal(remain,BigInt(saved.unresolvedLow)-backward);
console.log(JSON.stringify({n:32,oldFrontierProof:"3816a3fae1d549fe4386390390e41f4881abbd0d",stockRows:newRows.length,directedRootRows:cheap.accepted.length,distinct:covered.size,extraStrict:String(backward),lowStrict:String(BigInt(saved.lowStrict)+backward),lowOpen:String(remain),allStrict:String(BigInt(saved.allStrict)+backward),identity:"1",byEnergyOpen:residual.map(String)}));