"use strict";
const cp=require("node:child_process"),fs=require("node:fs"),assert=require("node:assert/strict");
function run(file,...args){return cp.execFileSync(process.execPath,["--max-old-space-size=110","--max-semi-space-size=1",file,...args.map(String)],{encoding:"utf8",maxBuffer:32000000});}
const n=55,N=BigInt(require("../../arithmetic/natural-normalized-21-169.json").rows.find(v=>v.order===55).normalizedUpper);
const pure=JSON.parse(run("full-odd-block-conditional.js",55)),old=JSON.parse(run("block-without-capacity.js",55)),even=JSON.parse(run("block-without-capacity.js",56));
for(let i=0;i<pure.rows.length;i++){assert(pure.rows[i][0]===old.rows[i][0]);if(BigInt(old.rows[i][1])>BigInt(pure.rows[i][1]))pure.rows[i][1]=old.rows[i][1];}
fs.writeFileSync("block-baseline-55.json",JSON.stringify(pure));fs.writeFileSync("block-baseline-56.json",JSON.stringify(even));run("build-block-capacity-join.js");
const rows=[];for(let L=90;L<=158;L+=2){
 fs.writeFileSync("all-raw-55.json",JSON.stringify({n,L,failures:[{rawMinimum:0}]}));
 const v=JSON.parse(run("energy-reflected-direct.js","all-raw-55.json"));assert(v.N===n&&v.L===L&&v.joined&&v.minRaw===0);
 let left=0,b=Infinity;for(const [lo,hi,z,mark,pass] of v.cells){assert(lo===left&&hi>=lo&&pass&&BigInt(z)*100000n>N);left=hi;b=Math.min(b,z);}assert(left===595518);rows.push({L,lower:b,cells:v.cells});
}
const lattice=JSON.parse(run("reflection-energy-grid55.js",n,160,162));assert(lattice.length===2);for(const v of lattice)assert(BigInt(Math.round(v.adjustedLower*1e7))*100000n>N);assert(164000>=54*55*55);
const high=require("./high-cut-58.json"),cap=require("./high-capacity-58.json");assert(high.interval.join(",")===".054,.126"&&cap.staticFrom===".126");
console.log(JSON.stringify({n,firstEnergy:90,normal:String(N),rows,lattice,fullOdd:pure},null,2));
