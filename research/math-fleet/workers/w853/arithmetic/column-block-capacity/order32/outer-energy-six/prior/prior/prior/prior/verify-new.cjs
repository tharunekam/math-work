"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),zlib=require("node:zlib"),spec=require("./manifest.json");
const api=require("./core/loader")(require("./core/stock-inputs.json")),crit=require("./core/budget-gibbs"),prices=require("./core/energy-score");
const bank={swap12:require("./endpoints37/bank-swap12.json"),swap23:require("./core/bank-swap23.json"),cycle:require("./core/bank-cycle.json")},base=api.get("./natural-normalized-21-169.json").rows.find(x=>x.order===32).permanent,block=api.get("./four-block-certificate"),kernels=new Map(),results=[];
for(const row of spec.rows){if(process.argv[2]&&process.argv[2]!==row.prefix.join(","))continue;
 const z=JSON.parse(zlib.gunzipSync(Buffer.from(fs.readFileSync(__dirname+"/"+row.file,"utf8"),"base64")));assert.equal(z.p.n,32);assert.deepEqual(z.p.fixedPrefix,row.prefix);assert.equal(z.p.analyticEnergy,"reflection-scale-panel");let r;
 if(row.banks.length){const key=row.banks.join(","),refs=row.banks.map(k=>bank[k]);assert.deepEqual(z.referenceInners,refs.map(x=>x.inner));if(!kernels.has(key))kernels.set(key,crit.kernel(api,prices,refs));r=kernels.get(key).check(z.p);}else r=api.check(z.p);
 assert.deepEqual(r,z.r);assert.equal(r.identity,"0");for(const w of z.p.open){assert.equal(w.length,31);const f=Array(32).fill(0);w.forEach((d,i)=>f[d]=i+1);const E=f.reduce((sum,x,i)=>sum+(x-i)**2,0);if(E===2||E===4)continue;
 const gs=[[8,5,3,3,5,8],[5,4,4,3,3,4,4,5],[7,3,3,3,3,3,3,7]];let accepted=false;
 for(const groups of gs){const g=block.tangent(f,block.columnWeights(f),groups,base);if(g.status==="bound"&&g.base[0]>g.base[1]){accepted=true;break;}}
 if(!accepted){let j=31;while(j&&f[j]===j)j--;if(j>0&&j<=4)accepted=api.get("./sparse-inner-minors").minor(32,f.slice(0,j+1))>BigInt(base);}
 assert(accepted,"unresolved full word "+w.join(","));}
 let fact=1n;for(let j=2;j<=31-row.prefix.length;j++)fact*=BigInt(j);assert.equal(r.open,String(z.p.open.length));assert.equal(BigInt(r.strict)+BigInt(r.open),fact);
 results.push({prefix:row.prefix,archive:row.archive,leaves:r.leaves,strict:String(fact),terminalChecks:z.p.open.length});}
assert(results.length>0);console.log(JSON.stringify({n:32,results}));