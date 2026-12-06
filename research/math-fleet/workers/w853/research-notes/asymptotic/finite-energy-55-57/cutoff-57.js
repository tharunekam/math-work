"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path"),os=require("node:os"),cp=require("node:child_process");
const source=__dirname,base=path.dirname(source),work=fs.mkdtempSync(path.join(os.tmpdir(),"w853-57-")),dir=path.join(work,"research-notes","asymptotic");
const overlay=["setup-domain.js","range-kernels.js","build-calibration55.js","static55.js","common-proposals55.js","make-medium55-signed.js","signed-finite-angular.js","prepare-small-order.js","prepare-small-coarse.js","coarse-small-panel.js","lattice-small-high.js","lattice-small-low.js","exact-energy-path.js","local-failure-thresholds.js","build-lattice-prices.js","coupled-energy-handoff.js","direct-55.js","last-reflection-57.js","check-overlay-domain.js"];
function copy(from,to){fs.mkdirSync(path.dirname(to),{recursive:true});fs.copyFileSync(from,to);}
function read(name){return JSON.parse(fs.readFileSync(path.join(dir,name),"utf8"));}
function run(name,...args){
 return cp.execFileSync(process.execPath,["--max-old-space-size=120","--max-semi-space-size=1",name,...args.map(String)],{cwd:dir,maxBuffer:16*1024*1024,encoding:"utf8",stdio:["ignore","pipe","pipe"]});
}
function paired(L,natural,rawMax){
 const z=JSON.parse(run("local-failure-thresholds.js",57,L)),name="current-local.json";assert(z.n===57&&z.L===L);
 fs.writeFileSync(path.join(dir,name),JSON.stringify(z));const h=JSON.parse(run("coupled-energy-handoff.js",name));
 if(z.failures.length===0){assert(h.local==="all"&&h.cells.length===0);return h;}
 const minimum=Math.min(...z.failures.map(v=>v.rawMinimum));assert(h.minRaw===minimum&&h.N===57&&h.L===L&&h.joined);
 let at=Math.max(0,minimum);for(const [a,b,v,,pass] of h.cells){assert(a===at&&b>=a&&pass&&BigInt(v)*100000n>natural);at=b;}
 assert(at===rawMax);return h;
}
try{
 for(const file of fs.readdirSync(base))if(file.endsWith(".js")||file==="centered-esp-by-degree-21-169.json")copy(path.join(base,file),path.join(dir,file));
 for(const name of ["../../arithmetic/natural-normalized-21-169.json","../../arithmetic/exact-cofactor-lags-21-60.json","natural-profile/profile.json"])copy(path.resolve(base,name),path.resolve(dir,name));
 for(const file of overlay)copy(path.join(source,file),path.join(dir,file));
 run("setup-domain.js");const range=JSON.parse(run("range-kernels.js"));
 const calibration=JSON.parse(run("build-calibration55.js"));run("prepare-lower.js",57,57);run("make-medium55-signed.js",57,57);run("build-lattice-prices.js");run("static55.js");
 const overlayAudit=JSON.parse(run("check-overlay-domain.js")),terminal=JSON.parse(run("last-reflection-57.js"));assert(terminal.interval.join(",")==="170/3249,.054");const proposals=JSON.parse(run("common-proposals55.js"));assert.deepEqual(proposals.orders,[55,56,57]);
 const capacity=read("high-capacity-58.json"),reflection=read("high-cut-58.json");assert(capacity.staticFrom===".126"&&reflection.interval.join(",")===".054,.126");
 const natural=BigInt(calibration.normalized.find(v=>v[0]===57)[2]),rawMax=read("variance-57-57-2000.json").rows[0].maxVariance;
 run("prepare-small-coarse.js",57);run("prepare-small-order.js",57);
 const local=[[2,18],[20,36],[38,52],[54,68]].flatMap(([a,b])=>JSON.parse(run("coarse-small-panel.js",57,a,b)));
 assert.equal(local.length,34);for(let j=0;j<local.length;j++)assert(local[j][0]===57&&local[j][1]===2*j+2&&local[j][2]>0);
 const joined=[];for(let L=70;L<=92;L+=2)joined.push(paired(L,natural,rawMax));
 const direct=[[94,142],[144,162]].map(([a,b])=>JSON.parse(run("direct-55.js",57,a,b)));
 let next=94;for(const h of direct)for(const c of h.proven){assert(c.n===57&&c.L===next&&c.K>=c.L&&c.K%2===0&&BigInt(c.lower)*100000n>natural);next=c.K+2;}
 assert(next===164);const refined=[];for(const L of [164,166,168]){const name="terminal-single.json";fs.writeFileSync(path.join(dir,name),JSON.stringify({n:57,L,failures:[{rawMinimum:0}]}));const h=JSON.parse(run("coupled-energy-handoff.js",name));assert(h.joined&&h.L===L&&h.minRaw===0);let at=0;for(const [a,b,v,,pass] of h.cells){assert(a===at&&b>=a&&pass&&BigInt(v)*100000n>natural);at=b;}assert(at===rawMax);refined.push(h);}assert(168+2===170);
 console.log(JSON.stringify({order:57,normalizedNaturalUpper:String(natural),range,calibration,capacity,reflection,terminal,overlayAudit,proposals,local,joined,direct,refined},null,2));
}finally{fs.rmSync(work,{recursive:true,force:true});}
