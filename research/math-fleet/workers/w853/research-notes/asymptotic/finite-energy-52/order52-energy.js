"use strict";
const fs=require("node:fs"),cp=require("node:child_process"),assert=require("node:assert/strict"),z=require("node:zlib"),crypto=require("node:crypto");
const n=52,L=Number(process.argv[2]),G=1193186062639n,gram=require("./primitive-gram53").gram(n);
function run(file,...args){return JSON.parse(cp.execFileSync(process.execPath,["--max-old-space-size=190",file,...args.map(String)],{encoding:"utf8",maxBuffer:32000000}));}
const save=(f,o)=>fs.writeFileSync(f,JSON.stringify(o));
function local(stem,dense) {
 const m=require("./small-fine-probe-52"),a=Math.floor(100000*L/n**2),b=a+1,p=m.prepare(m.q(a,100000),m.q(b,100000));
 const spec=[a,b,m.floorMicro(p.data.vmin)-1,m.ceilMicro(p.data.vmax)+1,m.ceilMicro(p.data.square)+1],record=require("./inputs-58-60.json").records[0];
 const h=require("./lattice-small-high").lowerPanel(n,...spec,record,{onlyIngredients:true}).f;
 const price=require("./"+stem+"-assignment").table(n,L,gram,h);
 save("local-"+L+".json",{n,L,spec});save("primitive-local-price-"+L+".json",price);save("primitive-price-"+L+".json",price);
 if(dense)save("primitive-local65-price-"+L+".json",require("./"+stem+"-assignment65").table(n,L,gram,h));
 const v=run(dense?"dense-local-primitive54.js":"local-primitive-54.js",L,"local-"+L+".json");
 assert(v.n===n&&v.L===L&&v.audit.length);assert.deepEqual(v.spec,spec);return v;
}
function direct(){
 save("raw.json",{n,L,failures:[{rawMinimum:0}]});const priced=L<=136;
 if(priced)save("primitive-price-"+L+".json",require(L<=108?"./past-assignment":"./primitive-assignment").table(n,L,gram));
 const r=run(priced?"direct-primitive-54.js":"energy-reflected-direct.js","raw.json",L===96||L===98?"fine":"coarse");
 assert(r.joined&&r.N===n&&r.L===L&&BigInt(r.upper)===G&&r.unit===1e7);let cursor=0,low=Infinity;
 for(const [a,b,v,,ok] of r.cells){assert(a===cursor&&b>=a&&ok&&BigInt(v)*100000n>G);cursor=b;low=Math.min(low,v);}
 assert.equal(cursor,629776);return {L,method:"direct",lower:low,cells:r.cells.length};
}
function small(){
 if(L<=36){const a=run("coarse-small-panel.js",n,L,L);assert(a.length===1&&a[0][0]===n&&a[0][1]===L&&a[0][2]>0);return {L,method:"coarse",gap:a[0][2]};}
 const edge=56<=L&&L<=66,v=local(edge?"edge":"past",48<=L&&L<=62);
 if(!v.failures.length)return {L,method:"local",gap:Math.min(...v.audit.map(c=>c[5]))};
 save("priced-local-"+L+".json",v);const cuts=run("threshold-grid.js",L);let cursor=Math.min(...v.failures.map(row=>row.rawMinimum));
 for(const row of cuts){assert(row[0]===cursor&&row[1]>cursor&&row[4]<8000000&&row[5]<8000000);cursor=row[1];}assert.equal(cursor,629776);
 if(cuts.every(row=>row[6]))return {L,method:"thresholds",cells:cuts.length};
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
assert(Number.isSafeInteger(L)&&L>=2&&L<=146&&L%2===0);
console.log(JSON.stringify(L<=82?small():direct()));
