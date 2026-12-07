import { readFileSync } from "node:fs";

function fitOrientations(labels, order, secondary, side, seed) {
  const n=order.length, width=labels.length, ranks=new Int16Array(width),endsX=new Int16Array(width),endsY=new Int16Array(width);
  const pathsX=new Uint32Array(width),pathsY=new Uint32Array(width);
  for(let i=0;i<n;i++)ranks[secondary[i]]=i;
  function evaluate(xBits,yBits) {
    let xmax=0,ymax=0,cx=0,cy=0;
    for(let a=0;a<n;a++){
      const i=order[a],bit=1<<i;let x=0,y=0,px=0,py=0;
      for(let b=0;b<a;b++){
        const j=order[b];
        if(ranks[j]<ranks[i]){if(endsX[j]>x){x=endsX[j];px=pathsX[j]}}
        else if(endsY[j]>y){y=endsY[j];py=pathsY[j]}
      }
      endsX[i]=x+labels[i]+Number(Boolean(xBits&bit));
      endsY[i]=y+labels[i]+Number(Boolean(yBits&bit));
      pathsX[i]=px|bit;pathsY[i]=py|bit;
      if(endsX[i]>xmax){xmax=endsX[i];cx=pathsX[i]}
      if(endsY[i]>ymax){ymax=endsY[i];cy=pathsY[i]}
    }
    return [xmax,ymax,cx,cy];
  }
  const all=order.reduce((m,i)=>m|(1<<i),0);let nodes=0;
  function visit(ones,zeros){
    ++nodes;const min=evaluate(ones,zeros);if(min[0]>side||min[1]>side)return null;
    const filled=(seed&~zeros)|ones, cur=evaluate(filled,all^filled);
    if(cur[0]<=side&&cur[1]<=side)return filled;
    const hor=cur[0]>side, path=hor?cur[2]:cur[3];
    let flags=path & (hor?filled:~filled) & ~(ones|zeros) & all;
    while(flags){
      const b=flags&-flags;flags^=b;
      let out=hor?visit(ones,zeros|b):visit(ones|b,zeros);
      if(out!==null)return out;
      if(hor)ones|=b;else zeros|=b;
    }
    return null;
  }
  const mask=visit(0,0);return {mask,nodes};
}



function codePacking(rect){
 const n=rect.length,left=(a,b)=>a[1]+a[3]<=b[1],below=(a,b)=>a[2]+a[4]<=b[2];
 function sorted(edges){const d=Array(n).fill(0),res=[];for(const a of edges)for(const v of a)d[v]++;
  while(res.length<n){let i=d.findIndex(k=>k===0);if(i<0)return null;d[i]=-1;res.push(i);for(let j of edges[i])d[j]--;}return res;}
 let pos=Array.from({length:n},()=>[]);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j&&(left(rect[i],rect[j])||below(rect[i],rect[j]))&&!(left(rect[j],rect[i])||below(rect[j],rect[i])))pos[i].push(j);
 let p=sorted(pos);if(!p)throw Error("first order");let neg=Array.from({length:n},()=>[]);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){let i=p[a],j=p[b],h=left(rect[i],rect[j]),v=below(rect[i],rect[j]);
  if(!h&&!v)throw Error("orientation clash");if(!v)neg[i].push(j);if(!h)neg[j].push(i);}
 const q=sorted(neg);if(!q)throw Error("second order");return {p,q};
}

function chainsForPair(p,q){
  const n=p.length,rank=Array(n);q.forEach((id,i)=>rank[id]=i);
  function chains(increasing){
    const precedes=(a,b)=>increasing?rank[a]<rank[b]:rank[a]>rank[b];
    const upward=Array.from({length:n},()=>[]), incoming=Array(n).fill(false);
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      if(!precedes(p[i],p[j]))continue;
      let cover=true;
      for(let k=i+1;k<j;k++)if(precedes(p[i],p[k])&&precedes(p[k],p[j])){cover=false;break;}
      if(cover){upward[p[i]].push(p[j]);incoming[p[j]]=true;}
    }
    const all=[];
    function visit(id,mask){const next=mask|(1<<id);if(!upward[id].length)all.push(next);
      else for(const child of upward[id])visit(child,next);
    }
    for(const id of p)if(!incoming[id])visit(id,0);
    return all;
  }
  return [chains(true),chains(false)];
}
function tryLabels(p,q,original,rest,side,seed,fit){
  const n=p.length,full=(1<<n)-1,labels=original.slice(),available=rest.filter(k=>!original.includes(k)).sort((a,b)=>a-b);
  const empty=original.flatMap((k,i)=>rest.includes(k)?[]:[i]);for(const i of empty)labels[i]=0;
  const chains=chainsForPair(p,q).map(group=>group.map(mask=>{
    let sum=0,size=0,holes=0;
    for(let i=0;i<n;i++)if(mask&(1<<i)){sum+=labels[i];size++;if(!labels[i])holes++;}
    return {mask,sum,size,holes};
  }));
  const incident=Array.from({length:n},(_,i)=>chains.flat().filter(c=>c.mask&(1<<i)));
  empty.sort((a,b)=>incident[b].length-incident[a].length||a-b);
  const bounds=new Map();
  function extremes(pool){
    if(bounds.has(pool))return bounds.get(pool);
    const k=available.filter((_,i)=>pool&(1<<i)),lo=[0],hi=[0];
    for(let j=0;j<k.length;j++){lo.push(lo[j]+k[j]);hi.push(hi[j]+k[k.length-1-j]);}
    const result={lo,hi};bounds.set(pool,result);return result;
  }
  let nodes=0,complete=0,orientationNodes=0;
  function visit(depth,pool){
    nodes++;const {lo,hi}=extremes(pool);
    for(const group of chains){
      let covered=0;
      for(const c of group){
        if(c.sum+lo[c.holes]>side)return null;
        if(c.sum+hi[c.holes]+c.size>=side)covered|=c.mask;
      }
      if(covered!==full)return null;
    }
    if(depth===empty.length){complete++;const z=fit(labels,p,q,side,seed);orientationNodes+=z.nodes;
      return z.mask===null?null:{labels:labels.slice(),orientation:z.mask};}
    const id=empty[depth], affected=incident[id];
    for(let k=0;k<available.length;k++){const bit=1<<k;if(!(pool&bit))continue;
      const label=available[k];labels[id]=label;for(const c of affected){c.sum+=label;c.holes--;}
      const out=visit(depth+1,pool^bit);
      for(const c of affected){c.sum-=label;c.holes++;}labels[id]=0;if(out)return out;
    }
    return null;
  }
  const solution=visit(0,(1<<available.length)-1);
  return {nodes,complete,orientationNodes,solution};
}
function neighborhood(order){
  const result=[order.slice()];
  for(let i=1;i<order.length;i++){const next=order.slice();[next[i-1],next[i]]=[next[i],next[i-1]];result.push(next);}
  return result;
}
function survey(anchor,first,fit){
  const mask=BigInt('0x'+anchor.mask),rest=Array.from({length:39},(_,i)=>i+1).filter(k=>(mask&(1n<<BigInt(k-1)))===0n);
  const P=neighborhood(first.order.p),Q=neighborhood(first.order.q),seed=first.placed.reduce((m,t,i)=>m|(Number(t[3]===t[0]+1)<<i),0);
  const r={mask:anchor.mask,pairs:0,partialAssignments:0,completePassingBounds:0,orientationNodes:0,solution:null};
  for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++){
    const z=tryLabels(P[i],Q[j],first.orderLabels,rest,134,seed,fit);
    r.pairs++;r.partialAssignments+=z.nodes;r.completePassingBounds+=z.complete;r.orientationNodes+=z.orientationNodes;
    if(z.solution){r.solution={i,j,...z.solution};return r;}
  }
  return r;
}

function reconstruct(p,q,labels,mask,side){
 const rank=Array(q.length);q.forEach((id,i)=>rank[id]=i);
 const tiles=Array(p.length);
 for(let a=0;a<p.length;a++){const id=p[a],label=labels[id];let x=0,y=0;
  for(let b=0;b<a;b++){const v=p[b],t=tiles[v];if(rank[v]<rank[id])x=Math.max(x,t[1]+t[3]);else y=Math.max(y,t[2]+t[4]);}
  const w=label+Number(Boolean(mask&(1<<id)));tiles[id]=[label,x,y,w,2*label+1-w];}
 const cells=new Uint8Array(side*side);for(const [k,x,y,w,h] of tiles){
  if(x<0||y<0||x+w>side||y+h>side||w*h!==k*(k+1))throw Error("tile bounds");
  for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*side+i]++)throw Error("overlap");}
 if(cells.some(x=>x!==1))throw Error("hole");return tiles;
}

const gather=(anchors,first)=>{
 const rows=anchors.map(a=>survey(a,first,fitOrientations));
 const controls=anchors.map(a=>{const K=a.tiles.map(t=>t[0]),{p,q}=codePacking(a.tiles);
  return [a.mask,...[0,4].map(num=>{const initial=K.slice();for(let j=0;j<num;j++)initial[(3*j+1)%K.length]=-1-j;
   const z=tryLabels(p,q,initial,K,58,0,fitOrientations);if(!z.solution)throw Error("positive control");
   reconstruct(p,q,z.solution.labels,z.solution.orientation,58);
   return {hidden:num,nodes:z.nodes,passing:z.complete,actualCells:58**2};
  })];});
 return {rows,controls};
};

const read = path => JSON.parse(readFileSync(new URL(path, import.meta.url),"utf8"));
const result=gather(read("n39-six-anchor-label-trades.json").positiveAnchors,read("near-134-packed.json").allTilesIn135);
if(JSON.stringify(result)!==JSON.stringify(read("adjacent-contact-chains.json")))throw Error("receipt mismatch");
console.log(JSON.stringify(result,null,2));
