import assert from "node:assert/strict";
import fs from "node:fs";
import {encodePacking} from "../../sequence-pair/order-packing.mjs";
import {repairBySwaps} from "../../sequence-pair/chain-rotation-and-label-swaps.mjs";
import {boundedRotationOrders} from "./bounded-origins.mjs";
const read = name => JSON.parse(fs.readFileSync(new URL(name,import.meta.url),"utf8"));
function makeGraph(s){let {p,q}=s,n=p.length,rank=new Map(q.map((a,j)=>[a,j])),ds=[];for(let d=0;d<2;d++){const masks=Array(n).fill(0n),pred=[],starts=[0];for(let t=0;t<n;t++){let i=p[t],covered=0n;for(let j=t-1;j>=0;j--){let a=p[j];if((rank.get(a)<rank.get(i))!==(d===0))continue;let b=1n<<BigInt(a);if(covered&b)continue;pred.push(a);covered|=b|masks[a]}masks[i]=covered;starts.push(pred.length)}ds.push({starts,p:pred})}return{order:[p,p],ds}}
const source=read("../../sequence-pair/exact-99-missing-44.json"), certificate=read("first-99-missing-44.json");
const seed=source.third, order=encodePacking(seed,certificate.orientationWitness.orderSeed);
const changed=seed.map(([k,x,y,w,h])=>{
 const label=certificate.targetReplacements[k]??k;
 return [label,x,y,w+label-k,h+label-k];
});
const solved=repairBySwaps(changed,makeGraph(order),[376,376],{swaps:3,radius:5,maxNodes:6000,rotationNodes:3000});
assert(solved.solution);assert.deepEqual(solved.solution.board,certificate.boards[2]);
assert.deepEqual(solved.solution.swaps,certificate.orientationWitness.swaps);
const seen=new Set();let cells=0;
for(const [b,arr] of certificate.boards.entries()){
 const side=certificate.sideLengths[b],grid=new Uint8Array(side*side);
 for(const [k,x,y,w,h]of arr){
  assert(!seen.has(k)&&Math.min(w,h)===k&&Math.max(w,h)===k+1);
  assert(x>=0&&y>=0&&x+w<=side&&y+h<=side);
  seen.add(k);for(let v=y;v<y+h;v++)for(let u=x;u<x+w;u++){assert.equal(grid[v*side+u]++,0);cells++;}
 }
}
assert.equal(cells,341420);assert.equal(seen.size,99);
assert.deepEqual(Array.from({length:100},(_,i)=>i+1).filter(k=>!seen.has(k)),[44]);
const free=boundedRotationOrders(certificate.boards[2],376,{radius:0,lineGate:true});assert(free.answer);assert(!free.capped);
console.log(JSON.stringify({cells,distinct:seen.size,missing:44,orderSearchNodes:solved.nodes,orientationNodes:solved.rotationNodes}));

const near=read("controls-and-bounds.json").pastSeeds["44"];
const hinted=boundedRotationOrders(near,376,{radius:84,nodes:8000,rotationNodes:20000,lineGate:true,hint:certificate.boards[2]});
assert(hinted.answer);assert(!hinted.capped);
