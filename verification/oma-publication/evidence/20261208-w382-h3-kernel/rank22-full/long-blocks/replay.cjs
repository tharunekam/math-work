const fs = require("node:fs");
const path = require("node:path");
const {fastEnumerateHalf}=require("../../rank22-cores/enumerate-free-halves.cjs");
const capacities = [0,1,2,3,3,4,5,5,6,7,8,8,8,9,9,10,10,11,11,12,12,13,13,14,14,15,15,16,17,17,18,18,18,19,20,20,20,21,21,21,22,22,22,23,23,24];
const geometry=fs.readFileSync(path.join(__dirname,"../../candidate-geometry.cjs"),"utf8");
const marker="function packs(a,b){";
if (geometry.split(marker).length!==2) throw Error("check the stock candidate model");
const addition="function boundedRight(a,b){\n   for(const [width,bound] of [[19,15],[21,14],[16,17]]){\n      if (cap(a&((1<<width)-1)) + bound <= goal) return true;\n   }\n   return false;\n }";
const model=geometry.replace(marker,addition+"\n function packs(a,b){if (boundedRight(a,b)) return true;");
const checker=new Function("module",model+";return module.exports")({exports:{}}).exactE142Continuation;
const source=fs.readFileSync(process.argv[2],"utf8");
const judge=checker(source,18);
const rows=[];
for(let prefix=0;prefix<8;prefix++){
  const row={prefix_words_mod_8:prefix,masks:0,root:0,states:0,max_states:0,max_depth:0};
  fastEnumerateHalf(45,22,capacities,w=>{
    const result=judge(w);
    if(!result.ok) throw Error("uncovered rank-22 half "+w);
    row.masks++;row.root+=Number(result.states===1);row.states+=result.states;
    row.max_states=Math.max(row.max_states,result.states);row.max_depth=Math.max(row.max_depth,result.depth);
  },{prefixWidth:3,prefixBits:prefix});
  rows.push(row);
}
console.log(JSON.stringify(rows,null,2));
