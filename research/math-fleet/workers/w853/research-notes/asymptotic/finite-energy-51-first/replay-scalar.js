"use strict";
const fs=require("node:fs"),assert=require("node:assert/strict"),table=require("./passing-shells.json"),gram=require("./research-notes/asymptotic/primitive-gram53").gram(51);
fs.writeFileSync("gram-full.json",JSON.stringify(gram));
const L=Number(process.argv[2]),row=table.find(q=>q.L===L);assert(row,"energy outside this checkpoint");
const packet=require(row.method==="gram-fine"?"./edge-v8.json":"./complete-v8.json"),original=fs.readFileSync(require.resolve("./cell-core51"),"utf8");
const source=original.replace("if(local.failures.length){","if(local.failures.length&&L*100000>=1700*n*n){").replace("f,'coarse'",["gram-fine","fine"].includes(row.method)?"f,'fine'":"f,'coarse'");
const load=s=>{const m={exports:{}};new Function("module",s)(m);return m.exports;};
let lib=load(source),E=lib.runtime(packet);
if(row.method==="coarse"){
 const a=E.call("coarse-small-panel",51,L,L);assert.equal(a.length,1);assert.deepEqual(a[0].slice(0,3),[51,L,row.gap]);console.log(JSON.stringify({L,method:row.method,gap:row.gap}));return;
}
if(["direct","fine","gram-fine"].includes(row.method)){
 if(row.method==="gram-fine"){
  packet.sources["conditioned-gram.js"]=fs.readFileSync(require.resolve("./conditioned-gram"),"utf8");
  packet.sources=require("./conditioned-assignment").setup(packet.sources,["past","row","left"]);
  lib=load(source.replaceAll("'past-assignment'","'edge-assignment'"));
 }
 const a=lib.direct51(packet,gram,L,row.mode).out;assert(a.joined&&a.upper===1193232823259);assert.deepEqual(a.cells,row.rawIntervals);
 assert.equal(a.cells[0][0],0);assert.equal(a.cells.at(-1)[1],642088);a.cells.forEach((v,i)=>{assert(v[4]&&100000n*BigInt(v[2])>1193232823259n);if(i)assert.equal(v[0],a.cells[i-1][1]);});
 console.log(JSON.stringify({L,method:row.method,lower:Math.min(...a.cells.map(v=>v[2])),cells:a.cells.length}));return;
}
const mode=row.method==="graph"&&L>=42?"dense":"ordinary",a=lib.local51(packet,gram,L,mode);
if(row.method==="local"){assert(!a.local.failures.length);assert.equal(Math.min(...a.local.audit.map(v=>v[5])),row.gap);console.log(JSON.stringify({L,method:row.method,gap:row.gap}));return;}
if(row.method==="tight"||L<=44){
 const size=row.method==="tight"?1:2,breaks=Array.from({length:70/size+1},(_,i)=>size*i);
 const raw=E.get("lattice-raw-price").pricesForVariance(51,L,breaks),joint=E.get("lattice-joint-price").pricesForVariance(51,L,breaks);
 E.data["primitive-price-"+L+".json"]=a.price;E.data["priced-local-"+L+".json"]=a.local;E.data["variance-51-51-exact.json"]={rows:[raw],jointRows:[joint]};
 const old="P=require('./variance-51-51-'+ss+'.json')";let t=E.sources["threshold-grid.js"];assert(t.includes(old));t=t.replace(old,'P=require("./variance-51-51-exact.json")');if(size===1)t=t.replaceAll("20000","10000");
 E.sources["threshold-exact.js"]=t;a.cuts=E.call("threshold-exact",L);
}
let cursor=Math.min(...a.local.failures.map(x=>x.rawMinimum));for(const x of a.cuts){assert.equal(x[0],cursor);assert(x[1]>x[0]);cursor=x[1];}assert.equal(cursor,642088);
if(row.method==="tight"){assert(a.cuts.every(v=>v[6]));assert.equal(a.cuts.length,row.cells);console.log(JSON.stringify({L,method:row.method,cells:row.cells}));return;}
assert.equal(a.cuts.filter(v=>!v[6]).length,row.cells);fs.writeFileSync("saved/local-"+L+".json",JSON.stringify(a));console.log(JSON.stringify({L,method:"prepared graph",cells:row.cells}));
