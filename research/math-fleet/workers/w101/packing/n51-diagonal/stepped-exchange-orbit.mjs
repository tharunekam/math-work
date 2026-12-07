import fs from "node:fs";
import crypto from "node:crypto";
const file = new URL("./N48-55-positive-catalogue.json", import.meta.url);
const bytes = fs.readFileSync(file);
const sha = crypto.createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex");
if (sha !== "15df751d7b79e17e00075633da48368ffa52da52") throw Error("unexpected input geometry");
const boards = JSON.parse(bytes).geometry;

function exchangeOrbit(boards, cap=25000) {
 const area=140, geometry=new Map(), masks=new Map(), queue=[], newMasks=[];
 const trans=(r,op)=>{let [k,x,y,w,h]=r;if(op&4){[x,y]=[y,x];[w,h]=[h,w]}if(op&1)x=area-w-x;if(op&2)y=area-h-y;return[k,x,y,w,h]};
 const inv=i=>i&4?4|((i&1)<<1)|((i&2)>>1):i;
 const mask=r=>r.reduce((m,t)=>m|(1n<<BigInt(t[0]-1)),0n).toString(16);
 const geom=tiles=>Array.from({length:8},(_,i)=>tiles.map(r=>trans(r,i)).sort((a,b)=>a[0]-b[0]).map(t=>t.join(",")).join(";")).sort()[0];
 function add(r,hist){const id=geom(r);if(geometry.has(id))return;geometry.set(id,hist.length);queue.push([r,hist]);const m=mask(r);if(!masks.has(m)){masks.set(m,r);if(hist.length)newMasks.push({mask:m,tiles:r,history:hist})}}
 for(const [m,r] of Object.entries(boards))add(r,[]);
 let attempts=0,moves=0;
 for(let ix=0;ix<queue.length&&ix<cap;ix++){
  const [r,hist]=queue[ix];
  for(let op=0;op<8;op++){
   const a=r.map(t=>trans(t,op)), keys=new Set(a.map(t=>t.join())),labels=new Set(a.map(t=>t[0]));
   function trade(src,dst,step){attempts++;if(!src.every(t=>keys.has(t.join())))return;
    const labelsRemoved=new Set(src.map(t=>t[0])), labelsNew=new Set(dst.map(t=>t[0]));
    if(labelsNew.size!==dst.length||dst.some(t=>t[0]<1||t[0]>48||!labelsRemoved.has(t[0])&&labels.has(t[0])))return;
    moves++;add(a.filter(t=>!labelsRemoved.has(t[0])).concat(dst).map(t=>trans(t,inv(op))),hist.concat([step]));
   }
   for(const [s,sx,sy,sw,sh] of a)for(const gap of [0,1,3,4])for(const dir of [0,1]){
    const k=dir?s-1:s;
    if(k<1|| (dir?sw!==k+1||sh!==k+2:sw!==k+1||sh!==k))continue;
    const x=sx-gap,y=sy;if(x<0)continue;
    const old=[[k,x+gap,y,k+1,k],[k+gap+1,x,y+k,k+gap+1,k+gap+2]];
    const main=[[k+1,x+gap,y,k+1,k+2],[k+gap,x,y+k+2,k+gap+1,k+gap]];
    const strips=gap===0?[[]]:gap===1?[[[1,x,y+k,1,2]]]:gap===3?[[[2,x,y+k,3,2]]]:[[[1,x,y+k,1,2],[2,x+1,y+k,3,2]],[[2,x,y+k,3,2],[1,x+3,y+k,1,2]]];
    for(const strip of strips){const other=main.concat(strip);trade(dir?other:old,dir?old:other,{op,k,gap,x,y,reverse:!!dir})}
   }
  }
 }
 for(const m of newMasks){let cells=new Uint8Array(area*area);if(mask(m.tiles)!==m.mask)throw Error("mask");for(let[k,x,y,w,h] of m.tiles){if(x<0||y<0||x+w>area||y+h>area||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("bounds");for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*area+i]++)throw Error("overlap")}if(cells.some(c=>c!==1))throw Error("hole")}
 return {boards:Object.keys(boards).length,geometry:geometry.size,visited:Math.min(queue.length,cap),masks:masks.size,newMasks,attempts,moves};
}
function patchIterator(tiles,max){
 const n=tiles.length,adj=Array(n).fill(0);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){const [,x,y,w,h]=tiles[i],[,u,v,a,b]=tiles[j];if((x+w===u||u+a===x)&&y<v+b&&v<y+h||(y+h===v||v+b===y)&&x<u+a&&u<x+w){adj[i]|=1<<j;adj[j]|=1<<i}}
 const sets=[[],tiles.map((_,i)=>1<<i)];for(let size=2;size<=max;size++){
  const next=new Set();for(const mask of sets[size-1]){let m=mask,neigh=0;while(m){let bit=m&-m;m^=bit;neigh|=adj[31-Math.clz32(bit)]}neigh&=~mask;while(neigh){let bit=neigh&-neigh;neigh^=bit;next.add(mask|bit)}}sets.push([...next]);
 }
 return sets;
}
function tilePatch(chosen,fixed,limit=12000,maxSolutions=15){
 const minX=Math.min(...chosen.map(t=>t[1])),minY=Math.min(...chosen.map(t=>t[2]));
 const width=Math.max(...chosen.map(t=>t[1]+t[3]))-minX,height=Math.max(...chosen.map(t=>t[2]+t[4]))-minY;
 const span=Array.from({length:Math.max(width,height)+1},(_,i)=>(1n<<BigInt(i))-1n);
 const xs=new Map(Array.from({length:width},(_,i)=>[1n<<BigInt(i),i]));
 const rows=Array(height).fill(0n);let area=0;
 for(const [k,x,y,w,h] of chosen){let bits=span[w]<<BigInt(x-minX);for(let j=y-minY;j<y+h-minY;j++)rows[j]|=bits;area+=w*h}
 const blocked=new Set(fixed.map(t=>t[0])),own=chosen.map(t=>t[0]).sort((a,b)=>a-b).join(",");
 const labels=Array.from({length:Math.min(48,width,height)},(_,i)=>i+1).filter(k=>k+1<=Math.max(width,height)&&!blocked.has(k)).reverse();
 const inUse=new Set(),placed=[],seen=new Set(),out=[];let nodes=0,capped=false;
 function rec(rem){
  if(++nodes>limit){capped=true;return true}
  if(!rem){const sig=[...inUse].sort((a,b)=>a-b).join(",");if(sig!==own&&!seen.has(sig)){seen.add(sig);out.push(placed.map(([k,x,y,w,h])=>[k,x+minX,y+minY,w,h]));}return out.length>=maxSolutions}
  let best=null;
  for(let y=0;y<height;y++)if(rows[y])for(let top=0;top<2;top++){
   const boundary=rows[y]&~(rows[top?y+1:y-1]??0n);
   for(let right=0;right<2;right++){
    let corners=boundary&~(right?rows[y]>>1n:rows[y]<<1n);
    while(corners){let q=corners&-corners;corners^=q;const x=xs.get(q), candidates=[];
     for(const k of labels){if(inUse.has(k)||k*(k+1)>rem)continue;
      for(let w=k;w<=k+1;w++){const h=2*k+1-w,px=right?x+1-w:x,py=top?y+1-h:y;
       if(px<0||py<0||px+w>width||py+h>height)continue;
       const bits=span[w]<<BigInt(px);if((rows[py]&bits)!==bits||(rows[py+h-1]&bits)!==bits)continue;
       let ok=true;for(let j=py+1;j<py+h-1;j++)if((rows[j]&bits)!==bits){ok=false;break}
       if(ok)candidates.push([k,px,py,w,h,bits]);}
      if(best&&candidates.length>=best.length)break;
     }
     if(!candidates.length)return false;if(!best||candidates.length<best.length)best=candidates;
    }
   }
  }
  if(!best)throw Error("uncovered cells have no corner");
  for(const [k,x,y,w,h,bits] of best){
   for(let j=y;j<y+h;j++)rows[j]^=bits;
   placed.push([k,x,y,w,h]);inUse.add(k);
   if(rec(rem-w*h))return true;
   placed.pop();inUse.delete(k);for(let j=y;j<y+h;j++)rows[j]^=bits;
  }
  return false
 }
 rec(area);return {out,nodes,capped}
}
function searchSmallExchanges(boards,getSets,fill,opts={}){
 const original=new Set(Object.keys(boards)), discoveries=new Map(), metrics=[];
 for(const [mask,board] of Object.entries(boards)){
  const small=board.filter(t=>t[0]<=(opts.maxLabel??20)), sets=getSets(small,opts.maxSize??6);
  let tested=0,nodes=0,capped=0,solutions=0;
  for(const size of opts.sizes??[5,6])for(const f of sets[size]){
   const chosen=small.filter((t,i)=>(f>>>i)&1),picks=new Set(chosen.map(t=>t[0])),fixed=board.filter(t=>!picks.has(t[0]));
   const o=fill(chosen,fixed,opts.budget??1200,12);tested++;nodes+=o.nodes;capped+=o.capped;
   for(const repl of o.out){solutions++;const tiles=fixed.concat(repl),m=tiles.reduce((acc,t)=>acc|1n<<BigInt(t[0]-1),0n).toString(16);
    if(!original.has(m)&&!discoveries.has(m)){const ms=new Uint8Array(19600),ls=new Set();
     for(const [k,x,y,w,h] of tiles){if(ls.has(k)||Math.min(w,h)!==k||Math.max(w,h)!==k+1||x<0||y<0||x+w>140||y+h>140)throw Error("invalid shape");ls.add(k);for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(ms[j*140+i]++)throw Error("overlap")}
     if(ms.some(c=>c!==1))throw Error("incomplete witness");
     discoveries.set(m,{mask:m,base:mask,removed:chosen,replacement:repl,tiles});}
   }
  }
  metrics.push({mask,tested,nodes,capped,solutions});
 }
 return {discoveries:[...discoveries.values()],metrics};
}
const result = exchangeOrbit(boards, 10000);
if (result.visited !== result.geometry) throw Error("unfinished orbit");
const small = searchSmallExchanges(boards, patchIterator, tilePatch, {maxLabel:18, sizes:[5,6], budget:550});
console.log(JSON.stringify({orbit:result, limited:small}, null, 2));
