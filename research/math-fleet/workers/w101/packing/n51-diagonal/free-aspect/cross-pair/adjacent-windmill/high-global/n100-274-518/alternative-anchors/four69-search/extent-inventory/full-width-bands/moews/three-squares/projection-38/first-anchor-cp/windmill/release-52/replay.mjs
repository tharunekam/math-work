import fs from "node:fs";
import assert from "node:assert/strict";
import {releaseSolve} from "./release.mjs";
import {rootCuts,enumerateReleaseSets} from "./enumerate-cuts.mjs";
import {rasterComponents,enumeratePacking} from "./verify-releases.mjs";
import {reconstruct} from "./reconstruct.mjs";
const read = name => JSON.parse(fs.readFileSync(new URL(name,import.meta.url),"utf8"));
const record=read("../99-missing-52.json"), previous=read("../../379x378.json");
const board=record.third, side=376, missing=52;
function raster(tiles,side){
 const masks=Array(side).fill(0n),labels=new Set();let cells=0;
 for(const [k,x,y,w,h] of tiles){
   assert(Number.isInteger(k)&&Number.isInteger(x)&&Number.isInteger(y)&&x>=0&&y>=0&&x+w<=side&&y+h<=side);
   assert(Math.min(w,h)===k&&Math.max(w,h)===k+1&&!labels.has(k));labels.add(k);
   const bits=((1n<<BigInt(w))-1n)<<BigInt(x);for(let i=y;i<y+h;i++){assert(!(bits&masks[i]));masks[i]|=bits;}cells+=w*h;
 }
 return {labels,cells};
}
for(const [idx,full] of previous.boards.slice(0,2).entries()){
 const s=[350,282][idx],ascending=full.slice().sort((a,b)=>a[0]-b[0]);
 for(let j=0;j<8;j++){
   const big=ascending.at(-1-j),small=ascending[j],partial=full.filter(t=>t[0]!==big[0]).map(t=>t[0]===small[0]&&j>1?[t[0],big[1],big[2],t[3],t[4]]:t);
   const recovered=releaseSolve(partial,big[0],s,{budget:1,nodes:1000});assert(recovered.result);assert.equal(raster(recovered.result,s).cells,s*s);
 }
 for(let j=0;j<7;j++){
   const miss=full[j][0],partial=full.filter(t=>t[0]!==miss),mask=(1n<<BigInt(j+5))|(1n<<BigInt(j+11));
   const test=enumeratePacking(partial,s,miss,rasterComponents(partial,s),mask);assert.equal(test.stage,2);assert.equal(raster(test.result.packing,s).cells,s*s);
 }
}
const check=raster(board,side);assert.equal(check.labels.size,37);assert.equal(check.cells,side*side-52*53);
const primary=releaseSolve(board,missing,side,{budget:10,nodes:50000,poseNodes:200000});
assert.equal(primary.counts.cap,false);assert.equal(primary.result,null);assert.equal(primary.counts.nodes,39776);
const cuts=rootCuts(board,side,missing),geometry=rasterComponents(board,side),stages=[0,0,0];
let visits=0;
const all=enumerateReleaseSets(board.length,cuts,10,mask=>{
 const r=enumeratePacking(board,side,missing,geometry,mask);stages[r.stage]++;
 if(r.stage===2){const v=r.result;assert.equal(v.packing,null);visits+=v.visits;}
});
assert.equal(cuts.length,21);assert.equal(all.configs,95490);assert.deepEqual(stages,[95413,0,77]);assert.equal(visits,516);
console.log(JSON.stringify({primary:primary.counts,all,stages,visits}));

const diverse=read("327-seed-orders.json"), distinct=new Set();
for(const row of diverse.records){const out=reconstruct(diverse,row),checked=raster(out,376);assert.equal(checked.cells,138620);assert.equal(checked.labels.size,37);assert(!checked.labels.has(52));distinct.add(JSON.stringify(out));}
assert.equal(distinct.size,327);
