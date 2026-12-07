"use strict";
const fs=require("node:fs"),path=require("node:path");
const root=__dirname,native=path.resolve(root,"../order49-native-44"),
 impl=path.resolve(root,"../order49-energy40/implementation"),solver=require(path.join(impl,"solver.js"));
const cell=Number(process.argv[2]),dir=path.join(root,"cells",String(cell));
const inventory=JSON.parse(fs.readFileSync(path.join(dir,"inventory.json"),"utf8"));
if(!inventory.full||inventory.cell!==cell)throw Error("incomplete inventory");
const M=require(path.join(native,"stream.js")).factory(k=>fs.readFileSync(path.join(native,"engine",k),"utf8"),44);
const scalar=M.scalar(),saved=require("./scalar.json");if(JSON.stringify(scalar)!==JSON.stringify(saved))throw Error("original scalar mismatch");
const bank=require(path.join(native,"bank/baseline/initial.json")).slice();
for(let i=0;i<113;i+=8)bank.push(...require(path.join(native,"bank/part-"+i,"planes-"+i+".json")));
const section=require("./graph-slice.js").slice(M,scalar,bank,cell,0,inventory.knownWords+1);
if(!section.exhausted||JSON.stringify(section.graph)!==JSON.stringify(inventory.graph))throw Error("inventory mismatch");
const read=k=>fs.readFileSync(path.join(impl,k),"utf8");
let done=0;for(let i=0;i<section.words.length;i+=1000){
 const w=require(path.join(dir,"words-"+i+".json"));
 if(JSON.stringify(w)!==JSON.stringify(section.words.slice(i,i+1000)))throw Error("original words differ");
 const expected=require(path.join(dir,"checked-"+i+".json")),r=solver.solveWords(read,44,w,expected);
 if(r.remaining.length||r.verified!==w.length)throw Error("unresolved graph word");
 done+=r.verified;
}
if(done!==inventory.knownWords)throw Error("total differs");
console.log(JSON.stringify({n:49,L:44,cell,verified:done}));
