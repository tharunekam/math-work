"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
function primarySizeTest(opt){
 const j=BigInt(opt.j),d=BigInt(opt.d),D=j*d,r=13313n+39936n*BigInt(opt.firstK),Q=D*r-d-1n,c=d*(j-1n)-1n;
 if(j%4n!==0n)return {status:"first-exceptional"};
 if(c%4n===3n)return {status:"two-ordinary",powers:[]};
 if(c%16n===1n)return {status:"order-at-least-sixteen"};
 let e=0,u=c-1n;while((u&1n)===0n){u>>=1n;e++;}
 const powers=[];
 for(let k=1;k<e;k++){const h=1n<<BigInt(k),N=(d+1n)**h+D**h;powers.push({k,n:String(N),belowLeastQ:N<Q});}
 return {status:powers.every(x=>x.belowLeastQ)?"r-orders-cleared-by-size":"possible-small-r-order",powers};
}
const dir=__dirname,pair=path.resolve(dir,".."),base=path.resolve(pair,"../../../.."),read=(d,n)=>JSON.parse(fs.readFileSync(path.join(d,n),"utf8"));
const old=path.join(base,"rank-five-18-boundaries/next/symbolic-19/paired/descendant-cofactor"),known=new Set([...read(old,"original-five.json").forms,...fs.readFileSync(path.join(old,"affine-pairs.txt"),"utf8").trim().split(/\r?\n/).map(x=>x.trim().split(/\s+/).join("/"))]),profiles=fs.readdirSync(pair).filter(n=>/^profiles-\d+\.json$/.test(n)).sort().flatMap(n=>read(pair,n));
let n=0,safe=0;const categories={},open=new Map();
for(const p of profiles)for(const o of p.options.filter(x=>x.kind==="descendant")){n++;const y=primarySizeTest(o),s=y.status;categories[s]=(categories[s]||0)+1;if(s==="possible-small-r-order")open.set(o.j+"/"+o.d,(open.get(o.j+"/"+o.d)||0)+1);
 if(known.has(o.j+"/"+o.d)&&BigInt(o.firstK)>=56385211681n&&BigInt(o.lastK)<=108936872768829n&&["r-orders-cleared-by-size","two-ordinary"].includes(s))safe++;}
assert.deepEqual({total:n,categories,oldCrtAndKnown52:safe,smallPowerUnresolvedFamilies:[...open],smallPowerUnresolvedLabels:[...open.values()].reduce((a,b)=>a+b,0)},read(dir,"primary-order-summary.json"));console.log(n,safe,categories);