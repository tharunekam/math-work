import assert from "node:assert/strict";
import fs from "node:fs";
import {separationGraph, supportedDomains, assignOnOrders} from "./interface-domains.mjs";
import {encodePacking} from "../../../sequence-pair/order-packing.mjs";

const read = file => JSON.parse(fs.readFileSync(new URL(file,import.meta.url),"utf8"));
const receipts = read("checks.json");
const controls = read("physical-controls.json").boards;
const near = read("../../379x378.json").boards[2];

function cellCheck(board, side) {
  const cells = new Uint8Array(side*side), seen = new Set();
  for (const [k,x,y,w,h] of board) {
    assert(!seen.has(k) && Math.min(w,h)===k && Math.max(w,h)===k+1);
    assert(x>=0 && y>=0 && x+w<=side && y+h<=side);
    seen.add(k);
    for (let v=y;v<y+h;v++) for (let u=x;u<x+w;u++) assert.equal(cells[v*side+u]++,0);
  }
  assert(cells.every(value => value===1));
}

function brute(graph, labels, side, domains) {
  const n=labels.length, slots=[...graph.order].sort((a,b)=>domains[a].length-domains[b].length);
  const used=new Set(), chosen=Array(n);
  let trials=0;
  function fits() {
    trials++;
    for (let d=0;d<2;d++) {
      const end=Array(n).fill(0);
      for (const i of graph.order) {
        let lo=0;
        for (const j of graph.axes[d].predecessors[i]) lo=Math.max(lo,end[j]);
        end[i]=lo+labels[chosen[i]>>1]+((chosen[i]&1)^d);
        if (end[i]>side) return false;
      }
    }
    return true;
  }
  function search(t) {
    if (t===n) return fits();
    const i=slots[t];
    for (const value of domains[i]) {
      const id=value>>1;
      if (used.has(id)) continue;
      used.add(id);chosen[i]=value;
      if (search(t+1)) return true;
      used.delete(id);
    }
    return false;
  }
  const result=search(0);
  return {result,trials};
}

let randomState=3754159;
function random() {
  randomState=(Math.imul(randomState,1664525)+1013904223)>>>0;
  return randomState/4294967296;
}
let yes=0,no=0,assignments=0;
for(let t=0;t<300;t++){
  const [side,original]=controls[t%controls.length];
  const labels=original.map(row=>row[0]), sequence=encodePacking(original,Math.floor(random()*1e8));
  if(t%3){
    const a=t&1?sequence.p:sequence.q, i=Math.floor(random()*a.length);
    const j=Math.min(a.length-1,Math.max(0,i+Math.floor(random()*14)-7));
    [a[i],a[j]]=[a[j],a[i]];
  }
  const movable=new Set();
  while(movable.size<4) movable.add(Math.floor(random()*labels.length));
  const domains=labels.map((k,i)=>movable.has(i)?[...movable].flatMap(j=>[2*j,2*j+1]):[2*i+original[i][3]-k]);
  if(t%5===2){
    const j=[...movable][0];
    domains[j]=domains[j].filter(v=>(v>>1)!==j);
  }
  const graph=separationGraph(sequence), truth=brute(graph,labels,side,domains);
  const result=assignOnOrders(graph,labels,side,domains,3000);
  assert(!result.capped);
  assert.equal(!!result.answer,truth.result);
  if(result.answer){ yes++; cellCheck(result.answer,side); } else no++;
  assignments+=truth.trials;
}
assert.deepEqual({yes,no,assignments},receipts.brute);
const labels=near.map(t=>t[0]), summary={};
for(const [seed,radius,expected] of receipts.nearCases){
  const graph=separationGraph(encodePacking(near,seed));
  const domains=labels.map(k=>labels.flatMap((l,j)=>Math.abs(l-k)<=radius?[2*j,2*j+1]:[]));
  const actual=supportedDomains(graph,labels,376,domains);
  assert.equal(actual?.reduce((n,row)=>n+row.length,0)??0,expected);
  (summary[radius]??=[0,0])[actual?1:0]++;
}
assert.deepEqual(summary,receipts.byRadius);
console.log(JSON.stringify({yes,no,assignments,byRadius:summary}));
