"use strict";
const fs=require("node:fs"),os=require("node:os"),path=require("node:path"),cp=require("node:child_process"),assert=require("node:assert/strict");
const source=__dirname,base=path.dirname(source),previous=path.join(base,"finite-energy-55-57"),work=fs.mkdtempSync(path.join(os.tmpdir(),"w853-order54-")),root=path.join(work,"research-notes","asymptotic"),n=54;
const overlays="setup-domain range-kernels static55 common-proposals55 signed-finite-angular prepare-small-order prepare-small-coarse coarse-small-panel lattice-small-high lattice-small-low exact-energy-path local-failure-thresholds build-lattice-prices coupled-energy-handoff check-overlay-domain expose-energy-costs block-without-capacity build-block-capacity-join".split(" ");
const current="configure-order54 calibrate-domain54 make-medium54 primitive-gram primitive-assignment primitive-assignment65 primitive-conditional primitive-case local-primitive-54 dense-local-primitive54 joint-primitive-cells strengthen-primitives order54-prices".split(" ");
function copy(a,b){fs.mkdirSync(path.dirname(b),{recursive:true});fs.copyFileSync(a,b);}
function read(file){return JSON.parse(fs.readFileSync(path.join(root,file),"utf8"));}
function write(file,data){fs.writeFileSync(path.join(root,file),JSON.stringify(data));}
function run(file,...args){try{return cp.execFileSync(process.execPath,["--max-old-space-size=200","--max-semi-space-size=2",file,...args.map(String)],{cwd:root,encoding:"utf8",maxBuffer:32000000,stdio:["ignore","pipe","pipe"]});}
 catch(e){throw Error(file+" "+args.join(" ")+"\n"+(e.stderr||e));}}
function js(file,...args){return JSON.parse(run(file,...args));}
function checkRaw(v,L,goal){assert(v.N===n&&v.L===L&&v.joined&&v.minRaw===0&&BigInt(v.upper)===goal);let at=0,b=Infinity;for(const [lo,hi,p,,ok]of v.cells){assert(lo===at&&hi>=lo&&ok&&BigInt(p)*100000n>goal);at=hi;b=Math.min(b,p);}assert(at===606516);return b;}
function joint(z,L,goal,rawFloor=0){assert(z.n===n&&z.L===L&&BigInt(z.natural)===goal);let at=Math.max(0,z.start),best=Infinity;
 for(const c of z.cells){assert(c[0]===at&&c[1]>=c[0]);at=c[1];if(c[2]==="open"){assert(c[1]<rawFloor);continue;}assert(c[2]==="empty"||c[2]==="proved");if(c[2]==="proved"){assert(BigInt(c[4])*100000n>goal);best=Math.min(best,c[4]);}}
 assert(at===z.max&&at===606516);return best;}
try{
 for(const f of fs.readdirSync(base))if(f.endsWith(".js")||f==="centered-esp-by-degree-21-169.json")copy(path.join(base,f),path.join(root,f));
 for(const f of ["../../arithmetic/natural-normalized-21-169.json","../../arithmetic/exact-cofactor-lags-21-60.json","natural-profile/profile.json"])copy(path.resolve(base,f),path.resolve(root,f));
 for(const h of overlays)copy(path.join(previous,h+".js"),path.join(root,h+".js"));for(const h of current)copy(path.join(source,h+".js"),path.join(root,h+".js"));
 run("configure-order54.js");run("setup-domain.js");const ranges=js("range-kernels.js"),cal=js("calibrate-domain54.js");assert.deepEqual(ranges.raw,[471,495,684,879]);assert.deepEqual(cal.orders,[54,54]);const goal=BigInt(cal.normalized[0][2]);assert(goal===1193098598922n);
 run("prepare-lower.js",54,54);run("make-medium54.js",54,54);run("build-lattice-prices.js");run("expose-energy-costs.js");run("static55.js");
 assert.deepEqual(js("check-overlay-domain.js").rawUpper,ranges.raw);assert.deepEqual(js("common-proposals55.js").orders,[54]);
 write("block-baseline-54.json",js("block-without-capacity.js",54));run("build-block-capacity-join.js");run("strengthen-primitives.js");
 run("prepare-small-coarse.js",54);run("prepare-small-order.js",54);
 const energies=[];
 for(const [lo,hi] of [[2,12],[14,24],[26,36],[38,48]])for(const r of js("coarse-small-panel.js",n,lo,hi)){assert(r[0]===n&&r[2]>0);energies.push([r[1],"cofactor",r[2]]);}
 for(let L=50;L<=72;L+=2){
  const w=js("local-failure-thresholds.js",n,L);assert(w.n===n&&w.L===L);write("local-"+L+".json",w);run("order54-prices.js",L,"local");
  const h=js("local-primitive-54.js",L,"local-"+L+".json");assert(h.n===n&&h.L===L);write("primitive-local-"+L+".json",h);
  if(!h.failures.length){energies.push([L,"local with primitive prices",Math.min(...h.audit.map(c=>c[5]))]);continue;}
  run("order54-prices.js",L,"joint");const z=js("joint-primitive-cells.js",L,1250);
  if(z.accepted){energies.push([L,"conditional direct",joint(z,L,goal)]);continue;}
  assert(L===62);run("order54-prices.js",L,"dense");const dense=js("dense-local-primitive54.js",L,"local-"+L+".json");assert(dense.n===n&&dense.L===L&&dense.failures.length>0);const rawFloor=Math.min(...dense.failures.map(c=>c.rawMinimum));energies.push([L,"two local partitions with conditional direct",joint(z,L,goal,rawFloor),rawFloor,Math.max(...z.cells.filter(c=>c[2]==="open").map(c=>c[1]))]);
 }
 for(let L=74;L<=156;L+=2){write("all-raw.json",{n,L,failures:[{rawMinimum:0}]});const mixed=L<=138;if(mixed)run("order54-prices.js",L,"plain");const z=js(mixed?"direct-primitive-54.js":"energy-reflected-direct.js","all-raw.json","coarse");energies.push([L,mixed?"unconditional direct with primitive prices":"unconditional direct",checkRaw(z,L,goal)]);}
 assert(energies.length===78&&energies.every((v,i)=>v[0]===2*i+2)&&158000>=54*n*n);
 const h=read("high-cut-58.json"),c=read("high-capacity-58.json");assert.deepEqual(h.orders,[54,54]);assert.deepEqual(h.interval,[".054",".126"]);assert.deepEqual(c.orders,[54,54]);assert(c.staticFrom===".126");
 console.log(JSON.stringify({order:n,naturalUpper:String(goal),energies,continuous:h.interval,staticFrom:c.staticFrom},null,2));
}finally{fs.rmSync(work,{recursive:true,force:true});}
