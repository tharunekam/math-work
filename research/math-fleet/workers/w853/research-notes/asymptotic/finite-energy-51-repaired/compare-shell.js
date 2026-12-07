"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict");
const {runtime}=require("./cell-core51"),gram=require("./research-notes/asymptotic/primitive-gram53").gram(51),L=Number(process.argv[2]),list=require("./repairs.json"),r=list.find(x=>x.L===L);assert(r);fs.writeFileSync('gram-full.json',JSON.stringify(gram));
const spec=r.price,packet=require(spec.backend==="exact"?"./edge-v8.json":"./complete-v8.json");
packet.sources=require("./dumbbell-correction51").adapt(packet.sources);
const mods=[require("./binding-schatten51"),require("./joint-exp-shift")];
if(r.method!=="original"){
 packet.data["schatten-lags51.json"]=require("./schatten-lags51.json");
 packet.data["reflected-lag51.json"]=require("./reflected-lag51.json");
 packet.data["cumulative-lags51.json"]=require("./cumulative-lags51.json");
 packet.sources["reflected-cell51.js"]=fs.readFileSync("./reflected-cell51.js","utf8");
 if(r.method==="graph")packet.sources=require("./threshold-and-moments51").adapt(packet.sources,mods);
 else for(const m of [require("./binding-reflected51"),...mods,require("./binding-cumulative51")])packet.sources=m.adapt(packet.sources);
}
if(r.method==="power"&&r.geometryCap!==null)packet.data["inputs-58-60.json"].mediumShape=require("./research-notes/asymptotic/interpolation-shape").verify(require("./research-notes/asymptotic/natural-profile/profile.json"),51,r.geometryCap);
if(spec.kind==="conditioned"){
 packet.sources["conditioned-gram.js"]=fs.readFileSync("./conditioned-gram.js","utf8");packet.sources=require("./conditioned-assignment").setup(packet.sources,["past","row","left"]);
}
const E=runtime(packet);
if(r.method==="graph"){
 let s=fs.readFileSync("./cell-core51.js","utf8").replace("if(local.failures.length){","if(false){");
 if(r.edge)s=s.replaceAll("'past-assignment'","'edge-assignment'").replaceAll("'past-assignment65'","'edge-assignment65'");
 const m={exports:{}};new Function("module",s)(m);
 const a=m.exports.local51(packet,gram,L,r.mode);E.data["priced-local-"+L+".json"]=a.local;E.data["primitive-price-"+L+".json"]=a.price;
 let name="threshold-grid";
 if(L<=44){const steps=Array.from({length:36},(_,i)=>2*i),raw=E.get("lattice-raw-price").pricesForVariance(51,L,steps),joint=E.get("lattice-joint-price").pricesForVariance(51,L,steps);
  E.data["variance-51-51-exact.json"]={rows:[raw],jointRows:[joint]};const mark="P=require('./variance-51-51-'+ss+'.json')";assert(E.sources["threshold-grid.js"].includes(mark));
  name="threshold-exact";E.sources[name+".js"]=E.sources["threshold-grid.js"].replace(mark,'P=require("./variance-51-51-exact.json")');
 }
 a.cuts=E.call(name,L);assert.deepEqual(a.cuts,r.cuts);const filename="saved/"+r.tag+"-"+L+".json";fs.writeFileSync(filename,JSON.stringify(a));console.log("corrected graph thresholds",L,a.cuts.length);return;
}
if(spec.kind!=="base"){
 const f=spec.kind==="conditioned"?"edge-assignment":spec.kind,price=E.get(f).table(51,L,gram);E.data["primitive-price-"+L+".json"]=price;
}
E.data["probe.json"]={n:51,L,failures:[{rawMinimum:0}]};
const y=E.call(spec.kind==="base"?"energy-reflected-direct":"direct-primitive-54","probe.json",r.grid);
assert(y.joined&&y.upper===1193232823259&&y.cells[0][0]===0&&y.cells.at(-1)[1]===642088);
y.cells.forEach((c,i)=>{assert(c[4]&&BigInt(c[2])*100000n>1193232823259n);if(i)assert.equal(c[0],y.cells[i-1][1]);});assert.deepEqual(y.cells,r.cells);console.log("corrected direct intervals",L,y.cells.length,Math.min(...y.cells.map(x=>x[2])));
