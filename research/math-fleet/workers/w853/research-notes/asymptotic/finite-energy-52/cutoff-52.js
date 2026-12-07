"use strict";
const fs=require("node:fs"),path=require("node:path"),os=require("node:os"),cp=require("node:child_process"),assert=require("node:assert/strict");
const here=__dirname,base=process.env.W853_ASYMPTOTIC_BASE||path.dirname(here),old54=path.join(base,"finite-energy-54"),old55=path.join(base,"finite-energy-55-57");
const work=fs.mkdtempSync(path.join(os.tmpdir(),"w853-order52-")),root=path.join(work,"research-notes/asymptotic");
function copy(a,b){fs.mkdirSync(path.dirname(b),{recursive:true});fs.copyFileSync(a,b);}
function run(file,...args){try{return cp.execFileSync(process.execPath,["--max-old-space-size=220","--max-semi-space-size=2",file,...args.map(String)],{cwd:root,encoding:"utf8",maxBuffer:48000000});}catch(e){throw Error(file+" "+args.join(" ")+"\n"+(e.stderr||e));}}
const js=(f,...a)=>JSON.parse(run(f,...a)),write=(f,x)=>fs.writeFileSync(path.join(root,f),JSON.stringify(x)),read=f=>JSON.parse(fs.readFileSync(path.join(root,f)));
try {
 for(const f of fs.readdirSync(base))if(f.endsWith(".js")||f==="centered-esp-by-degree-21-169.json")copy(path.join(base,f),path.join(root,f));
 for(const f of ["../../arithmetic/natural-normalized-21-169.json","../../arithmetic/exact-cofactor-lags-21-60.json","../../arithmetic/natural-occupancy-37-54.json","../../arithmetic/column-block-capacity/four-block-certificate.js","../../arithmetic/column-block-capacity/tangent.js","../../arithmetic/column-block-capacity/transposition-panels.js","natural-profile/profile.json"])copy(path.resolve(base,f),path.resolve(root,f));
 for(const n of "range-kernels signed-finite-angular prepare-small-order prepare-small-coarse coarse-small-panel lattice-small-high lattice-small-low exact-energy-path local-failure-thresholds build-lattice-prices expose-energy-costs".split(" "))copy(path.join(old55,n+".js"),path.join(root,n+".js"));
 for(const n of "primitive-gram primitive-assignment primitive-assignment65 primitive-conditional".split(" "))copy(path.join(old54,n+".js"),path.join(root,n+".js"));
 for(const f of fs.readdirSync(here))if((f.endsWith(".js")&&f!=="cutoff-52.js")||f==="choices52.json")copy(path.join(here,f),path.join(root,f));
 run("setup-domain.js");const ranges=js("range-kernels.js");assert.deepEqual(ranges.raw,[478,504,706,886]);
 const cal=js("calibrate-domain53.js");assert.deepEqual(cal.orders,[52,52]);assert.equal(cal.normalized[0][2],"1193186062639");
 run("prepare-lower.js",52,52);run("make-medium53.js",52,52);run("build-lattice-prices.js");run("expose-energy-costs.js");run("static55.js");
 assert.deepEqual(js("check-overlay-domain.js").rawUpper,ranges.raw);assert.deepEqual(js("common-proposals55.js").orders,[52]);
 const block=js("block-without-capacity.js",52);write("block-baseline-52.json",block);
 run("build-block-capacity-join.js");const reflected=js("high-reflected52.js"),cap=read("high-capacity-58.json");
 assert.deepEqual(reflected.interval,[".054",".126"]);assert.deepEqual(cap.orders,[52,52]);assert.equal(cap.staticFrom,".126");
 run("prepare-small-coarse.js",52);run("prepare-small-order.js",52);run("configure-dense.js");run("strengthen-primitives.js");run("prepare-past53.js");run("prepare-edge52.js");run("prepare-references52.js");
 const energies=[];const first=JSON.parse(fs.readFileSync(path.join(here,"cutoff-52-first.json")));
 for(let L=2;L<=146;L+=2){
  const out=js("order52-energy.js",L);assert.equal(out.L,L);
  if(out.method==="enumeration"){const f=first.enumerated.find(a=>a.L===L);assert(f&&out.visits===f.visits&&out.leaves===f.leaves&&out.streamSha256===f.streamSha256);}
  energies.push(out);
 }
 assert.equal(energies.length,73);assert(148000>54*52*52);
 console.log(JSON.stringify({order:52,naturalUpper:"1193186062639",energies,continuous:reflected.interval,staticFrom:cap.staticFrom},null,2));
}finally{fs.rmSync(work,{recursive:true,force:true});}
