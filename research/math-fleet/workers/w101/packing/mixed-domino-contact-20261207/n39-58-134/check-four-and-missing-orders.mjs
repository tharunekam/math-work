import {readFileSync} from "node:fs";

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

function searchNeighborhood(A,side,count,required,firstRank,lastRank,fit){
 const labels=A.orderLabels,original=A.order,n=labels.length;
 const seed=A.placed.reduce((m,t,i)=>m|(Number(t[3]===t[0]+1)<<i),0);
 const trial=Array(count+1).fill(0),success=Array(count+1).fill(0),L=Array(n),R=Array(n);
 let answer=null;
 function physicallyPossible(p,q){
   const rank=new Int8Array(n);for(let i=0;i<q.length;i++)rank[q[i]]=i;
   for(let i=0;i<p.length;i++){const z=p[i],k=labels[z];let x=0,y=0;
     for(let t=0;t<i;t++){let j=p[t];if(rank[j]<rank[z]){if(L[j]>x)x=L[j];}else if(R[j]>y)y=R[j];}
     if(x+k>side||y+k>side)return false;L[z]=x+k;R[z]=y+k;
   }
   return true;
 }
 function insertions(order,z){
  return Array.from({length:order.length+1},(_,i)=>order.slice(0,i).concat([z],order.slice(i)));
 }
 function extend(p,q,todo,at){
  const step=todo.length-at;
  trial[step]++;
  if(!physicallyPossible(p,q))return false;
  const v=fit(labels,p,q,side,seed);
  if(v.mask===null)return false;
  success[step]++;
  if(at===todo.length){answer={p,q,orientation:v.mask};return true;}
  const z=todo[at],ps=insertions(p,z),qs=insertions(q,z);
  for(const np of ps)for(const nq of qs)if(extend(np,nq,todo,at+1))return true;
  return false;
 }
 let ordinal=0,visited=0;
 function choose(removed,start){
  if(answer)return;
  if(removed.length<count){
   for(let j=start;j<=n-(count-removed.length);j++){removed.push(j);choose(removed,j+1);removed.pop();if(answer)return;}
   return;
  }
  const id=ordinal++;
  if(id<firstRank||id>lastRank||(required>=0&&!removed.includes(required)))return;
  visited++;
  const p=original.p.filter(z=>!removed.includes(z)),q=original.q.filter(z=>!removed.includes(z));
  const inserts=removed.slice().sort((a,b)=>labels[b]-labels[a]);
  extend(p,q,inserts,0);
 }
 choose([],0);return {visited,trial,success,answer};
}

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),"utf8"));
const near=read("near-134-packed.json"),expected=read("four-and-missing-order-results.json");
function compare(actual,ref){
 if(actual.answer!==ref.solution||actual.visited!==ref.triples_or_quartets||JSON.stringify(actual.trial)!==JSON.stringify(ref.trials)||JSON.stringify(actual.success)!==JSON.stringify(ref.survivors))throw Error("target mismatch");
}
function controls(b){
 const X={placed:b.tiles,orderLabels:b.tiles.map(t=>t[0]),order:codePacking(b.tiles)},rows=[];
 for(const mode of ["quad","missing"]){
  const n=X.placed.length;let A=X,count=4,required=-1;
  if(mode==="missing"){const t=codePacking(b.tiles.slice(0,-1));A={...X,order:{p:[...t.p,n-1],q:[...t.q,n-1]}};count=3;required=n-1;}
  const z=searchNeighborhood(A,58,count,required,0,12000,fitOrientations);if(!z.answer)throw Error("missing control");
  reconstruct(z.answer.p,z.answer.q,A.orderLabels,z.answer.orientation,58);
  rows.push({mode,cells:3364,trials:z.trial,survivors:z.success});
 }
 return {mask:b.mask,rows};
}
const all=read("n39-six-anchor-label-trades.json").positiveAnchors.map(controls);
if(JSON.stringify(all)!==JSON.stringify(expected.positive_controls))throw Error("controls mismatch");
const full=searchNeighborhood(near.allTilesIn135,134,4,-1,0,12649,fitOrientations);
compare(full,expected.full_reference);
const part=near.exact134.placed,t=codePacking(part),k=near.exact134.missing[0],n=part.length;
const extension={placed:[...part,[k,0,0,k,k+1]],orderLabels:[...part.map(a=>a[0]),k],order:{p:[...t.p,n],q:[...t.q,n]}};
const seed=extension.placed.reduce((mask,a,i)=>mask|(Number(a[3]===a[0]+1)<<i),0);
if(fitOrientations(extension.orderLabels,t.p,t.q,134,seed).mask===null)throw Error("24-rectangle reference does not fit");
const sparse=searchNeighborhood(extension,134,3,n,0,2299,fitOrientations);
compare(sparse,expected.partial_reference);
console.log(JSON.stringify(expected,null,2));
