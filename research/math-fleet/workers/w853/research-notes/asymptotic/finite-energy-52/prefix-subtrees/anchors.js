"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const project=process.env.W853_ROOT||path.resolve(__dirname,"../../../.."),column=path.join(project,"arithmetic/column-block-capacity");
const natural=require(path.join(project,"arithmetic/natural-normalized-21-169.json")).rows;
const {anchor52}=require(path.join(process.env.W853_ORDER52||path.join(__dirname,".."),"fixed-law52.js")),groups=require(path.join(column,"transposition-panels")).groups;
function runtime(packet) {
 const cache={};function get(name){name=name.replace(/^\.\//,"");if(!cache[name]){const m={exports:{}};new Function("module","require",packet.sources[name+".js"])(m,get);cache[name]=m.exports;}return cache[name];}
 return {get};
}
function anchor(n,f){
 const choices=groups(n),P=natural.find(v=>v.order===n),sources={};
 for(const k of ["tangent","four-block-certificate"])sources[k+".js"]=fs.readFileSync(path.join(column,k+".js"),"utf8");
 return anchor52({sources,natural:{naturalPermanent:P.permanent}},runtime,f,choices);
}
module.exports={anchor};
if(require.main===module){const [n,x,y]=process.argv.slice(2).map(Number),f=Array.from({length:n},(_,i)=>i);if(x&&y)[f[x],f[y]]=[f[y],f[x]];console.log(JSON.stringify(anchor(n,f)));}
