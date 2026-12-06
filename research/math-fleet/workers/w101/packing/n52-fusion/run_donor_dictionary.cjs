"use strict";
const fs=require("node:fs"),path=require("node:path");
const {slotBoard}=require("./cross_inventory.cjs");
const {symmetry,fuseDonors}=require("./fuse_donors.cjs");
const {solveDictionary,poseDictionary}=require("./pose_dictionary.cjs");
function families() {
  const read=(p)=>JSON.parse(fs.readFileSync(path.resolve(__dirname,p),"utf8"));
  const fresh=[36,42,48].flatMap(i=>read("../n51-diagonal/free-aspect/siss22/coordinate-optimization-"+i+".json"))
    .filter(v=>v.N===52).map(v=>({mask:v.anchorMask,board:v.all.map(([k,x,y,width,height])=>({k,x,y,width,height}))}));
  const all=[...fresh,...read("n52-pose-fusions-0.json").rows];
  const fused=all.map((v,i)=>fuseDonors(198,v.board,(i<4?all:all.slice(0,4)).map(s=>s.board),0,0));
  return {all,fused,sources:[...all.map(v=>v.board),...fused.map(v=>v.board)]};
}
function run(radius,budget) {
  const {all,fused,sources}=families();
  return {radius,rows:all.map((v,i)=>{
    const p=poseDictionary(198,v.board,sources,radius,slotBoard,symmetry);
    return {mask:v.mask,original_overlap:fused[i].begin,fused_overlap:fused[i].energy,
      ...solveDictionary(198,v.board.map(t=>t.k),p,budget,true)};
  })};
}
if(require.main===module) console.log(JSON.stringify(run(Number(process.argv[2]||0),
  process.argv[3]===undefined?Infinity:Number(process.argv[3])),null,2));
module.exports={run,families};
