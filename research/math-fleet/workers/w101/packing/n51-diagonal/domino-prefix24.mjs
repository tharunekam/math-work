import fs from "node:fs";

function fillDominoBoard(fixed,available,side=140,options={}){
 const mask=Array.from({length:side+1},(_,k)=>(1n<<BigInt(k))-1n),full=mask[side];
 const free=Array(side).fill(full),placed=[],xy=new Map(Array.from({length:side},(_,x)=>[1n<<BigInt(x),x]));
 let rem=side*side,used=new Set(),nodes=0,budget=false,dead=null;
 let solutions=[],seen=new Set(),cap=options.cap??10000,maxSolutions=options.maxSolutions??1;
 const availableSorted=[...new Set(available)].sort((a,b)=>b-a);
 const cellMask=t=>mask[t[3]]<<BigInt(t[1]);
 function use(t,remove){const [k,x,y,w,h]=t,bits=cellMask(t);for(let j=y;j<y+h;j++){if(remove&&(free[j]&bits)!==bits)throw Error("overlap");free[j]^=bits;}rem+=(remove?-1:1)*w*h;}
 for(const t of fixed){use(t,true);used.add(t[0])}
 if(availableSorted.some(k=>used.has(k)))throw Error("fixed tile available");
 function optionsAt(x,y,right,top,limit){
  const out=[];for(const k of availableSorted){if(used.has(k)||2*k*k>rem)continue;for(const w of [k,2*k]){const h=2*k*k/w,px=right?x-w+1:x,py=top?y-h+1:y;if(px<0||py<0||px+w>side||py+h>side)continue;let bits=mask[w]<<BigInt(px),ok=true;for(let j=py;j<py+h;j++)if((free[j]&bits)!==bits){ok=false;break}if(ok){out.push([k,px,py,w,h]);if(out.length>=limit)return out;}}}return out
 }
 function rec(){
  if(++nodes>cap){budget=true;return true}
  if(!rem){const sig=placed.map(t=>t[0]).sort((a,b)=>a-b).join(",");if(!seen.has(sig)){seen.add(sig);solutions.push(placed.map(t=>t.slice()));}return solutions.length>=maxSolutions;}
  let best=null;
  for(let y=0;y<side;y++)if(free[y])for(let top=0;top<2;top++){
   const adj=free[y]&(top?(y===side-1?full:full^free[y+1]):(y===0?full:full^free[y-1]));
   for(let right=0;right<2;right++){let cur=adj&~(right?free[y]>>1n:free[y]<<1n);while(cur){let low=cur&-cur;cur^=low;const x=xy.get(low),out=optionsAt(x,y,right,top,best?.length??1000);if(out.length===0){if(placed.length===0)dead=[x,y,right,top];return false}if(!best||out.length<best.length)best=out}}
  }
  if(!best)throw Error("uncovered cells have no corner");
  for(const t of best){used.add(t[0]);use(t,true);placed.push(t);if(rec())return true;placed.pop();use(t,false);used.delete(t[0]);}
  return false
 }
 rec();return {solutions,nodes,budget,dead}
}
const nodes = Number(process.argv[2] ?? 1500000);
if (!Number.isSafeInteger(nodes) || nodes < 1) throw Error("invalid node budget");
const side = 70;
const fixed = [[24,0,0,24,48]];
const result = fillDominoBoard(fixed, Array.from({length:23}, (_,i) => i+1), side, {cap:nodes, maxSolutions:20});
for (const candidate of result.solutions) {
  const tiles = fixed.concat(candidate);
  const cells = new Uint8Array(side*side), labels = new Set();
  for (const [k,x,y,w,h] of tiles) {
    if (labels.has(k) || k < 1 || k > 24 || w*h !== 2*k*k ||
        Math.min(w,h) !== k || Math.max(w,h) !== 2*k || x < 0 || y < 0 || x+w > side || y+h > side)
      throw Error("invalid domino placement");
    labels.add(k);
    for (let j=y; j<y+h; j++) for (let i=x; i<x+w; i++) if (cells[j*side+i]++) throw Error("overlap");
  }
  if (cells.some(c => c!==1)) throw Error("uncovered cell");
}
console.log(JSON.stringify({scope:"One 70-square with domino24 fixed to the lower left. Exact first-inventory search with a node budget. A complete N48 witness also needs its complementary 70-square.",side,fixed,...result},null,2));
