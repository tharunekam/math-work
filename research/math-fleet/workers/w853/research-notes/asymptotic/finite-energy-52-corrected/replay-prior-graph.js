"use strict";
const fs=require('node:fs'),z=require('node:zlib'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const n=52,L=Number(process.argv[2]),gram=require('./primitive-gram53').gram(n);
const row=require('./old-small-boxes.json').find(q=>q.L===L),prior=require('./historical-graphs.json').enumerated.find(r=>r.L===L);
if(!row||!prior)throw Error('expected historical graph energy');
function graph(){const v=row.local,cuts=row.cuts,edge=56<=L&&L<=66;
 const planes=JSON.parse(z.gunzipSync(fs.readFileSync("planes52.json.gz"))),c=require("./references52").features(L,v,cuts,planes);
 const k=c.tests[0].length,ds=new Map();function add(a){assert(a.length<=k);while(a.length<k)a.push(0);ds.set(a.join(","),a);}
 for(let i=0;i<k;i++)add(Array.from({length:k},(_,j)=>+(i===j)));
 for(const a of require("./choices52.json").directions[Math.max(56,Math.min(70,L))])add(a.slice());
 const anchor=require("./anchor52.json"),evaluate=require("./fixed-law52").evaluate52,sha=crypto.createHash("sha256");let buf="",least=null;
 const mode=edge?"./standard-edge-enum52":"./standard-enumeration",ctx=edge?"./edge-gram52":"./past-gram";
 const e=require(mode).enumerate(n,L,c.C,c.tests,[...ds.values()],gram,require("./exact-energy-path").visit,require(ctx).context,(f,mask)=>{
  const cert=evaluate(anchor,f,L);assert(cert&&cert.strict);if(least===null||cert.lower<least)least=cert.lower;
  for(let d=1;d<n;d++)if(f[d]!==d)buf+=d+":"+f[d]+",";
  buf+=" "+mask+"\n";if(buf.length>=65536){sha.update(buf);buf="";}
 });sha.update(buf);
 return {L,method:"enumeration",...e,streamSha256:sha.digest("hex"),logLowerUnits:least,unit:10000000};
}
const r=graph();assert.equal(r.leaves,prior.leaves);assert.equal(r.visits,prior.visits);assert.equal(r.streamSha256,prior.streamSha256);
assert.equal(r.logLowerUnits,prior.logLowerUnits);console.log(JSON.stringify(r));
