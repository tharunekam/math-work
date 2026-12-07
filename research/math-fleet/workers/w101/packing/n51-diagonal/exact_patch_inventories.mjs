import fs from "node:fs";
function fillOblongBoard(fixed,available,side=140,options={}){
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
  const out=[];for(const k of availableSorted){if(used.has(k)||k*(k+1)>rem)continue;for(let w=k;w<=k+1;w++){const h=2*k+1-w,px=right?x-w+1:x,py=top?y-h+1:y;if(px<0||py<0||px+w>side||py+h>side)continue;let bits=mask[w]<<BigInt(px),ok=true;for(let j=py;j<py+h;j++)if((free[j]&bits)!==bits){ok=false;break}if(ok){out.push([k,px,py,w,h]);if(out.length>=limit)return out;}}}return out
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
function patchIterator(tiles,max){
 const n=tiles.length,adj=Array(n).fill(0);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const [,x,y,w,h]=tiles[i],[,u,v,a,b]=tiles[j];if((x+w===u||u+a===x)&&y<v+b&&v<y+h||(y+h===v||v+b===y)&&x<u+a&&u<x+w){adj[i]|=1<<j;adj[j]|=1<<i}}
 const sets=[[],tiles.map((_,i)=>1<<i)];for(let size=2;size<=max;size++){
  const next=new Set();for(const mask of sets[size-1]){let m=mask,neigh=0;while(m){let bit=m&-m;m^=bit;neigh|=adj[31-Math.clz32(bit)]}neigh&=~mask;while(neigh){let bit=neigh&-neigh;neigh^=bit;next.add(mask|bit)}}sets.push([...next]);
 }
 return sets;
}
function patchInventoryScan(a,patches,fill,opts={}){
 const prefix=Array.from({length:48},(_,i)=>i+1),area=k=>k*(k+1);
 const byArea=new Map();
 function catalog(next,len,items,total){
  if(items.length){let pairs=byArea.get(total);if(!pairs)byArea.set(total,pairs=[]);pairs.push(items.slice());}
  if(!len)return;
  for(let k=next;k<=48;k++){items.push(k);catalog(k+1,len-1,items,total+area(k));items.pop();}
 }
 catalog(1,opts.maxAdd??4,[],0);
 const boards=new Map(),rs=[];
 for(const size of opts.sizes??[2,3,4]){
  let tried=0,compatible=0,capped=0,nodes=0,visited=0,hits=0;
  for(const mask of patches[size]){
   visited++;const chosen=a.filter((_,i)=>mask>>i&1),fixed=a.filter((_,i)=>!(mask>>i&1)),still=new Set(fixed.map(t=>t[0])),old=chosen.map(t=>t[0]).sort((a,b)=>a-b).join(",");
   const total=chosen.reduce((s,t)=>s+area(t[0]),0);
   const w=Math.max(...chosen.map(t=>t[1]+t[3]))-Math.min(...chosen.map(t=>t[1]));
   const h=Math.max(...chosen.map(t=>t[2]+t[4]))-Math.min(...chosen.map(t=>t[2]));
   for(const ks of byArea.get(total)??[]){
    if(ks.some(k=>still.has(k)||k>Math.min(w,h)||k+1>Math.max(w,h))||ks.join(",")===old)continue;
    compatible++;const sig=[...still,...ks].reduce((m,k)=>m|(1n<<BigInt(k-1)),0n).toString(16);
    if(boards.has(sig))continue;
    const o=fill(fixed,ks,140,{cap:opts.cap??5000});tried++;nodes+=o.nodes;capped+=o.budget;
    if(o.solutions.length){let replacement=o.solutions[0];boards.set(sig,{mask:sig,size,removed:chosen,replacement,tiles:[...fixed,...replacement]});hits++;}
   }
  }
  rs.push({size,visited,compatible,tried,capped,nodes,hits});
 }
 return {boards:[...boards.values()],receipts:rs};
}
const boards = JSON.parse(fs.readFileSync(process.argv[2], "utf8")).geometry;
const known = new Set(Object.keys(boards));
for (const [base, tiles] of Object.entries(boards)) {
  const result = patchInventoryScan(tiles, patchIterator(tiles, 4), fillOblongBoard, {sizes:[3,4],maxAdd:4,cap:4000});
  for (const board of result.boards) if (!known.has(board.mask)) {
    known.add(board.mask);
    console.log(JSON.stringify({base,...board}));
  }
  console.error(JSON.stringify({base,receipts:result.receipts}));
}
