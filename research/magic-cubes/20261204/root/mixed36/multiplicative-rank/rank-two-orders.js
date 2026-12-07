"use strict";

// Run with Node.js. All labels are order ranks, independent of numerical exponents.
const assert = require("node:assert/strict");
const edges = Array.from({ length: 9 }, (_, k) => [Math.floor(k / 3), 3 + k % 3]);
const directions = [];
for (const transpose of [false, true]) {
  for (const [i, j] of [[0, 1], [0, 2], [1, 2]]) {
    directions.push([0, 1, 2].map(k => transpose ? [3*k+i, 3*k+j] : [3*i+k, 3*j+k]));
  }
}
const adjacent = [0, 2, 3, 5].flatMap(i => directions[i]);

function isClosed(mask) {
  let components = [0, 1, 2, 3, 4, 5];
  edges.forEach(([i, j], k) => {
    if ((mask >>> k) & 1) {
      const left = components[i], right = components[j];
      components = components.map(x => x === right ? left : x);
    }
  });
  return edges.every(([i, j], k) =>
    (components[i] === components[j]) === Boolean((mask >>> k) & 1));
}

const closed=Array.from({length:512},(_,i)=>i).filter(isClosed);
function checkTriangle(patterns) {
 const steps=[], comparisons=[];
 for(let i=0;i<9;i++){if(i%3<2)steps.push([i,i+1]);if(i<6)steps.push([i,i+3]);
 for(let j=0;j<9;j++)if(i!==j)comparisons.push([i,j]);}
 let ordered=0, distinct=0, compatible=0, survivors=0;
 for(const a of patterns) for(const b of patterns) {
 if(!steps.every(([i,j])=>a[i]<a[j] || b[i]<b[j]))continue;ordered++;
 if(new Set(a.map((v,i)=>5*v+b[i])).size!==9)continue;distinct++;
 const less=comparisons.filter(([i,j])=>a[i]<=a[j]&&b[i]<=b[j]);
 const extra=steps.filter(([i,j])=>b[i]<=b[j]);
 for(const c of patterns) if(less.every(([i,j])=>c[i]>c[j])){ compatible++; if(extra.every(([i,j])=>c[i]>c[j])) survivors++; }
 }return {ordered,distinct,compatible,survivors}
}
const patterns=[];
function visit(mask,level,labels){
  if(!mask){patterns.push(labels);return;}
  for(const next of closed){
    if(next===mask||(next&mask)!==next)continue;
    const removed=mask^next;
    visit(next,level+1,labels.map((old,k)=>(removed>>k&1)?level:old));
  }
}
visit(511,0,Array(9).fill(-1));
const keys=new Set(patterns.map(v=>v.join("")));
const rectangles=[];
for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(let k=0;k<3;k++)for(let l=k+1;l<3;l++){
  rectangles.push([3*i+k,3*i+l,3*j+k,3*j+l]);
}
const antipodal=patterns.filter(v=>keys.has(v.map(n=>Math.max(...v)-n).join("")));
const axisOnly=antipodal.filter(v=>rectangles.every(ix=>!ix.every(j=>v[j]===v[ix[0]])));
const axisStrings=axisOnly.map(v=>v.join("")).sort();
const expectedAxes=[];
for(const a of [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]){
 expectedAxes.push(a.join("").repeat(3),a.map(n=>String(n).repeat(3)).join(""));
}
assert.deepEqual(axisStrings,expectedAxes.sort());
const triangle=checkTriangle(patterns);
assert.deepEqual(triangle,{ordered:29524,distinct:2790,compatible:452,survivors:0});
console.log(JSON.stringify({weakOrders:patterns.length,antipodal:antipodal.length,axisStrings,triangle},null,2));
