"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),os=require("node:os"),cp=require("node:child_process");
const source=__dirname,base=path.dirname(source),work=fs.mkdtempSync(path.join(os.tmpdir(),"w853-56-")),dir=path.join(work,"research-notes","asymptotic");
const overlay=["setup-domain.js","range-kernels.js","build-calibration55.js","static55.js","common-proposals55.js","make-medium55-signed.js","signed-finite-angular.js","prepare-small-order.js","prepare-small-coarse.js","coarse-small-panel.js","lattice-small-high.js","lattice-small-low.js","exact-energy-path.js","local-failure-thresholds.js","build-lattice-prices.js","coupled-energy-handoff.js","direct-55.js","last-reflection-57.js","check-overlay-domain.js"];
overlay.push("exact-energy-exceptions.js","intersect-raw-exceptions.js","expose-energy-costs.js","local-direct-score-dual.js","intersect-gain-verifier.js","intersect-gain-finer.js","reflection-energy-grid55.js","block-without-capacity.js","build-block-capacity-join.js");
function copy(from,to){fs.mkdirSync(path.dirname(to),{recursive:true});fs.copyFileSync(from,to);}
function read(name){return JSON.parse(fs.readFileSync(path.join(dir,name),"utf8"));}
function run(name,...args){
 return cp.execFileSync(process.execPath,["--max-old-space-size=120","--max-semi-space-size=1",name,...args.map(String)],{cwd:dir,maxBuffer:16*1024*1024,encoding:"utf8",stdio:["ignore","pipe","pipe"]});
}
function write(name,value){fs.writeFileSync(path.join(dir,name),JSON.stringify(value));}
const n=56;
try{
 for(const file of fs.readdirSync(base))if(file.endsWith(".js")||file==="centered-esp-by-degree-21-169.json")copy(path.join(base,file),path.join(dir,file));
 for(const name of ["../../arithmetic/natural-normalized-21-169.json","../../arithmetic/exact-cofactor-lags-21-60.json","natural-profile/profile.json"])copy(path.resolve(base,name),path.resolve(dir,name));
 for(const file of overlay)copy(path.join(source,file),path.join(dir,file));
 run("setup-domain.js");const range=JSON.parse(run("range-kernels.js")),cal=JSON.parse(run("build-calibration55.js")),natural=BigInt(cal.normalized.find(v=>v[0]===n)[2]);
 run("prepare-lower.js",55,56);run("make-medium55-signed.js",55,56);run("build-lattice-prices.js");run("expose-energy-costs.js");run("static55.js");
 const audit=JSON.parse(run("check-overlay-domain.js")),proposals=JSON.parse(run("common-proposals55.js"));
 assert.deepEqual(audit.rawUpper,[473,495,684,854]);assert.deepEqual(proposals.orders,[55,56,57]);
 const block={};for(const order of [55,56]){block[order]=JSON.parse(run("block-without-capacity.js",order));write("block-baseline-"+order+".json",block[order]);}run("build-block-capacity-join.js");
 run("prepare-small-coarse.js",n);run("prepare-small-order.js",n);
 const all=[],coarse=[[2,16],[18,32],[34,48],[50,62]].flatMap(([a,b])=>JSON.parse(run("coarse-small-panel.js",n,a,b)));
 for(const row of coarse){assert(row[0]===n&&row[2]>0);all.push([row[1],"local",row[2]]);}
 function check(d,lower){assert(d.N===n&&d.upper===Number(natural)&&d.joined&&d.minRaw===lower);let v=Math.max(0,lower),best=Infinity;for(const [a,b,z,,ok] of d.cells){assert(a===v&&b>=a&&ok&&BigInt(z)*100000n>natural);v=b;best=Math.min(best,z);}assert(v===584912);return best;}
 for(let L=64;L<=92;L+=2){
  const w=JSON.parse(run("local-failure-thresholds.js",n,L));assert(w.n===n&&w.L===L);write("local-current.json",w);
  if(!w.failures.length){all.push([L,"local"]);continue;}
  const lower=Math.min(...w.failures.map(a=>a.rawMinimum));
  if(L===68){
   const d=JSON.parse(run("coupled-energy-handoff.js","local-current.json","coarse"));write("direct-current.json",d);
   const dual=JSON.parse(run("intersect-gain-verifier.js","local-current.json","direct-current.json"));assert(dual.n===n&&dual.L===L);
   const failed=dual.additional.filter(v=>v.kind==="open"),r={...d,cells:failed.map(v=>[v.lo,v.hi,v.best,v.degree,false])};write("open-current.json",r);
   const fine=JSON.parse(run("intersect-gain-finer.js","local-current.json","open-current.json"));assert(fine.accepted&&fine.n===n&&fine.L===L);all.push([L,"joint dual",failed.length,fine.additional.length]);continue;
  }
  const d=JSON.parse(run("coupled-energy-handoff.js","local-current.json"));if(d.joined){all.push([L,"local then direct",check(d,lower)]);continue;}
  assert(L===66);write("direct-current.json",d);const r=JSON.parse(run("intersect-raw-exceptions.js","local-current.json","direct-current.json",32));assert(r.n===n&&r.L===L&&!r.limited&&r.leaves===0&&r.rows.length===0);all.push([L,"empty exact assignment intersection",r.nodes]);
 }
 for(let L=94;L<=150;L+=2){write("single-current.json",{n,L,failures:[{rawMinimum:0}]});const r=JSON.parse(run("energy-reflected-direct.js","single-current.json"));all.push([L,"direct or reflected",check(r,0)]);}
 const uncovered=JSON.parse(run("reflection-energy-grid55.js",n,152,168));assert.equal(uncovered.length,9);
 for(const v of uncovered){assert(v.n===n&&BigInt(Math.round(v.adjustedLower*1e7))*100000n>natural);all.push([v.L,"reflection",Math.round(v.adjustedLower*1e7)]);}
 for(let i=0;i<all.length;i++)assert.equal(all[i][0],2*i+2);assert.equal(all.length,84);assert(170000>=54*n*n);
 const refl=read("high-cut-58.json"),capacity=read("high-capacity-58.json");assert(refl.interval.join(",")===".054,.126"&&capacity.staticFrom===".126");
 console.log(JSON.stringify({order:n,naturalUpper:String(natural),smallToReflected:all,reflected:refl,capacityFrom:capacity.staticFrom,rangeCaps:range.raw},null,2));
}finally{fs.rmSync(work,{recursive:true,force:true});}
