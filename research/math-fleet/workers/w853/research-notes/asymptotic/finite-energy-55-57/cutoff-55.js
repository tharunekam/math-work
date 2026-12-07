"use strict";
const fs=require("node:fs"),os=require("node:os"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
const source=__dirname,base=path.dirname(source),temp=fs.mkdtempSync(path.join(os.tmpdir(),"w853-order55-")),dir=path.join(temp,"research-notes","asymptotic"),n=55;
const overlays="setup-domain range-kernels build-calibration55 static55 common-proposals55 make-medium55-signed signed-finite-angular prepare-small-order prepare-small-coarse coarse-small-panel lattice-small-high lattice-small-low exact-energy-path local-failure-thresholds build-lattice-prices coupled-energy-handoff direct-55 check-overlay-domain exact-energy-exceptions intersect-raw-exceptions expose-energy-costs local-direct-score-dual intersect-gain-verifier reflection-energy-grid55 block-without-capacity build-block-capacity-join full-odd-block-conditional verify-high-55 score-endpoint-55 sparse-five-55 planes-55".split(" ");
function copy(a,b){fs.mkdirSync(path.dirname(b),{recursive:true});fs.copyFileSync(a,b);}
function run(name,...args){return cp.execFileSync(process.execPath,["--max-old-space-size=180","--max-semi-space-size=1",name,...args.map(String)],{cwd:dir,encoding:"utf8",maxBuffer:64000000,stdio:["ignore","pipe","pipe"]});}
function write(name,data){fs.writeFileSync(path.join(dir,name),JSON.stringify(data));}
function js(name,...args){return JSON.parse(run(name,...args));}
try{
 for(const file of fs.readdirSync(base))if(file.endsWith(".js")||file==="centered-esp-by-degree-21-169.json")copy(path.join(base,file),path.join(dir,file));
 for(const f of ["../../arithmetic/natural-normalized-21-169.json","../../arithmetic/exact-cofactor-lags-21-60.json","natural-profile/profile.json","../../arithmetic/column-block-capacity/four-block-certificate.js","../../arithmetic/column-block-capacity/tangent.js","../../arithmetic/column-block-capacity/transposition-panels.js"])copy(path.resolve(base,f),path.resolve(dir,f));
 for(const h of overlays)copy(path.join(source,h+".js"),path.join(dir,h+".js"));
 run("setup-domain.js");const range=js("range-kernels.js"),cal=js("build-calibration55.js"),natural=BigInt(cal.normalized.find(x=>x[0]===n)[2]);
 run("prepare-lower.js",55,56);run("make-medium55-signed.js",55,56);run("build-lattice-prices.js");run("expose-energy-costs.js");run("score-endpoint-55.js");run("static55.js");
 assert.deepEqual(js("check-overlay-domain.js").rawUpper,[473,495,684,854]);assert.deepEqual(js("common-proposals55.js").orders,[55,56,57]);
 for(const a of [55,56])write("block-baseline-"+a+".json",js("block-without-capacity.js",a));run("build-block-capacity-join.js");
 run("prepare-small-coarse.js",55);run("prepare-small-order.js",55);
 const small=[[2,16],[18,32],[34,44],[46,54]].flatMap(([a,b])=>js("coarse-small-panel.js",n,a,b));
 assert(small.length===27&&small.every((v,i)=>v[0]===n&&v[1]===2*i+2&&v[2]>0));
 const rows=[],needed=[];for(let L=56;L<=88;L+=2){
  const w=js("local-failure-thresholds.js",n,L);assert(w.n===n&&w.L===L);write("local.json",w);
  if(!w.failures.length){rows.push([L,"local"]);continue;}
  const name=L>=70?"energy-reflected-direct.js":"coupled-energy-handoff.js",mode=L===58||L===62?"coarse":"adaptive";
  const v=js(name,"local.json",mode);assert(v.N===n&&v.L===L&&v.upper===Number(natural));const minimum=Math.min(...w.failures.map(r=>r.rawMinimum));assert(v.minRaw===minimum);
  let at=Math.max(0,minimum);for(const [a,b,t,degree,ok] of v.cells){assert(a===at&&a<=b);if(ok)assert(BigInt(t)*100000n>natural);at=b;}assert(at===595518);
  if(v.joined){rows.push([L,"conditional direct"]);continue;}
  write("direct.json",v);let r;if(L===58||L===60){r=js("intersect-raw-exceptions.js","local.json","direct.json",30000);}
  else{const du=js("intersect-gain-verifier.js","local.json","direct.json");assert(du.n===n&&du.L===L);if(du.accepted){rows.push([L,"conditional dual"]);continue;}
   write("dual.json",du);r=js("sparse-five-55.js","local.json","direct.json","dual.json");}
  assert(r.n===n&&r.L===L&&!r.limited&&r.rows.length===r.leaves);if(r.leaves){const name="exceptions-"+L+".json";write(name,r);needed.push(name);}
  rows.push([L,"exact assignments",r.leaves]);
 }
 assert(rows.length===17&&rows.every((r,i)=>r[0]===56+2*i));write("cases.json",needed);const planes=js("planes-55.js","cases.json");assert(planes.remaining===0);
 const high=js("verify-high-55.js");assert(high.n===n&&high.firstEnergy===90&&high.rows.length===35&&high.rows.every((v,i)=>v.L===90+2*i)&&high.lattice.length===2);
 console.log(JSON.stringify({order:n,naturalUpper:String(natural),rangeCaps:range.raw,small,energy:rows,verifiedExceptionalRows:planes.number,planes:planes.proofs,high:high.rows.map(v=>[v.L,v.lower]),lattice:high.lattice,continuousFrom:".054"},null,2));
}finally{fs.rmSync(temp,{recursive:true,force:true});}
