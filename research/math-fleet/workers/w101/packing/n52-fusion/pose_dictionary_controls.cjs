"use strict";
const {solveDictionary}=require("./pose_dictionary.cjs");
const {symmetry}=require("./fuse_donors.cjs");
function validate(side,labels,tiles) {
  if (!tiles||tiles.length!==labels.length||new Set(tiles.map(p=>p.k)).size!==labels.length)
    throw Error("wrong tile inventory");
  const expected=new Set(labels),grid=new Uint8Array(side*side);
  for (const p of tiles) {
    if(!expected.has(p.k)||Math.min(p.width,p.height)!==p.k||Math.max(p.width,p.height)!==p.k+1||
       p.x<0||p.y<0||p.x+p.width>side||p.y+p.height>side) throw Error("bad physical pose");
    for(let y=p.y;y<p.y+p.height;y++)for(let x=p.x;x<p.x+p.width;x++)
      if(grid[y*side+x]++)throw Error("overlapping physical tiles");
  }
  if(grid.some(x=>x!==1))throw Error("uncovered cell");
}
function conflicts(a,b) {
  return a.x<b.x+b.width&&b.x<a.x+a.width&&a.y<b.y+b.height&&b.y<a.y+a.height;
}
function reference(labels,poses) {
  const sets=labels.map(k=>poses.filter(p=>p.k===k)).sort((a,b)=>a.length-b.length),chosen=[];
  function next(i) {
    if(i===sets.length)return true;
    for(const p of sets[i])if(chosen.every(q=>!conflicts(p,q))){
      chosen.push(p);if(next(i+1))return true;chosen.pop();
    }
    return false;
  }return next(0);
}
function test(boards) {
  let dihedral=0,physical=0,controls=0,yes=0,no=0,visited=0,checkedCells=0;
  for(const [i,{side,tiles}] of boards.entries()){
    const b=tiles.map(([k,x,y,width,height])=>({k,x,y,width,height})),labels=b.map(p=>p.k);
    for(let mode=0;mode<8;mode++) {
      const sym=symmetry(side,b,mode),res=solveDictionary(side,labels,sym);
      if(res.status!=="witness")throw Error("rejects an available physical board");
      validate(side,labels,res.witness);physical++;checkedCells+=side*side;
    }
    const orbit=Array.from({length:8},(_,m)=>symmetry(side,b,m)).flat();
    const canon=solveDictionary(side,labels,orbit,Infinity,true);
    if(canon.status!=="witness")throw Error("rejects a complete orbit");
    validate(side,labels,canon.witness);dihedral++;
    for(let testId=0;testId<4;testId++){
      const options=[];
      for(const [j,p] of b.entries()){
        if(j!==((i+testId)%b.length)||testId%2===0)options.push(p);
        if(j%5===testId%5||j===(i+testId)%b.length)for(const [dx,dy] of [[1,0],[-1,0],[0,1],[0,-1]]){
          const x=p.x+dx,y=p.y+dy;
          if(x>=0&&y>=0&&x+p.width<=side&&y+p.height<=side)options.push({...p,x,y});
        }
      }
      const ref=reference(labels,options),actual=solveDictionary(side,labels,options);
      if ((actual.status==="witness")!==ref||actual.status==="incomplete")throw Error("differs from independent exhaustive control");
      if(ref){validate(side,labels,actual.witness);yes++;}else no++;
      visited+=actual.stats.nodes;controls++;
    }
  }
  return {boards:boards.length,dihedral,physical,checkedCells,controls,yes,no,visited};
}
module.exports={test};
if(require.main===module){
  const fs=require("node:fs"),path=require("node:path");
  const dir=path.resolve(__dirname,"../n51-diagonal/free-aspect/siss21");
  const boards=[0,250,500,750].flatMap(start=>JSON.parse(fs.readFileSync(path.join(dir,"coordinates-"+start+".json"),"utf8")));
  console.log(JSON.stringify(test(boards)));
}
