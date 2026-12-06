import {readFileSync} from "node:fs";
import {fileURLToPath, pathToFileURL} from "node:url";
import {coordinateCut, overlap} from "../n48-28-196/joint_coordinate_cut.mjs";

// Pack the exact complement of a certified first board. Candidate free
// rectangles are maximal axis-aligned empty rectangles. After a placement,
// split every intersected empty rectangle and discard contained rectangles.
export function packComplement(side, labels, {seed=1,trials=1000}={}) {
  let rng=seed>>>0;
  const rand=()=>((rng=(Math.imul(1664525,rng)+1013904223)>>>0)/4294967296);
  const target=labels.reduce((a,k)=>a+k*(k+1),0);
  if(target!==side*side||new Set(labels).size!==labels.length)throw Error("Invalid complementary inventory");
  let best=null;
  for(let iter=0;iter<trials;iter++){
    const spread=[.10,.25,.55,.9,1.6][iter%5];
    const sequence=labels.map(k=>[k,k*(1+spread*(rand()-.5))]).sort((a,b)=>b[1]-a[1]);
    let free=[[0,0,side,side]], tiles=[], omitted=[];
    const criterion=iter%4, corner=iter%6, fuzz=.5+rand()*4;
    for(const [k] of sequence){
      let bestFit=null,score=Infinity;
      for(const [x,y,rw,rh]of free)for(const w of [k,k+1]){
        const h=2*k+1-w;if(w>rw||h>rh)continue;
        const dw=rw-w,dh=rh-h,short=Math.min(dw,dh),long=Math.max(dw,dh);
        const flat=criterion===0?short+.014*long:criterion===1?(rw*rh-w*h)/(4*k):
          criterion===2?.65*short+.22*long:Math.min(x+rw,y+rh)*.08+short+.035*long;
        const corners=corner<4?[[x+(corner%2?dw:0),y+(corner>=2?dh:0)]]:
          [[x,y],[x+dw,y],[x,y+dh],[x+dw,y+dh]];
        for(const [u,v]of corners){
          let extra=0;
          if(corner>=4){
            if(u===0||u+w===side)extra+=h;
            if(v===0||v+h===side)extra+=w;
            for(const [,a,b,c,d]of tiles){
              if(a+c===u||u+w===a)extra+=Math.max(0,Math.min(v+h,b+d)-Math.max(v,b));
              if(b+d===v||v+h===b)extra+=Math.max(0,Math.min(u+w,a+c)-Math.max(u,a));
            }
          }
          const val=flat-extra*.08+rand()*fuzz;
          if(val<score){score=val;bestFit=[k,u,v,w,h];}
        }
      }
      if(!bestFit){omitted.push(k);continue;}
      tiles.push(bestFit);
      const [,u,v,w,h]=bestFit,out=[];
      for(const rect of free){
        const [x,y,sw,sh]=rect,R=x+sw,B=y+sh;
        if(u>=R||u+w<=x||v>=B||v+h<=y){out.push(rect);continue;}
        if(x<u)out.push([x,y,u-x,sh]);
        if(u+w<R)out.push([u+w,y,R-u-w,sh]);
        if(y<v)out.push([x,y,sw,v-y]);
        if(v+h<B)out.push([x,v+h,sw,B-v-h]);
      }
      free=out.filter(([x,y,a,b],i)=>!out.some(([u,v,c,d],j)=>
        i!==j && u<=x && v<=y && x+a<=u+c && y+b<=v+d && (a<c||b<d||j<i)));
    }
    const missed=omitted.reduce((acc,k)=>acc+k*(k+1),0);
    if(!best||missed<best.missed)best={missed,omitted,tiles,iteration:iter};
    if(!missed)break;
  }
  return best;
}

// Insert all omitted rectangles into the most lightly occupied grid region,
// retaining their true independent orientations. Rebuild the summed-area
// table after each insertion, so the candidate cost counts rectangle pairs.
export function completeSeed(side, partial, order) {
  const tiles=partial.map(t=>t.slice());
  for(const k of order){
    const stride=side+1,prefix=new Int32Array(stride*stride);
    for(const [,x,y,w,h]of tiles){
      prefix[y*stride+x]++;prefix[y*stride+x+w]--;
      prefix[(y+h)*stride+x]--;prefix[(y+h)*stride+x+w]++;
    }
    for(let y=0;y<side;y++)for(let x=0;x<side;x++){
      const p=y*stride+x;
      if(x)prefix[p]+=prefix[p-1];
      if(y)prefix[p]+=prefix[p-stride];
      if(x&&y)prefix[p]-=prefix[p-stride-1];
    }
    const table=new Int32Array(stride*stride);
    for(let y=0;y<side;y++){
      let acc=0;
      for(let x=0;x<side;x++){
        acc+=prefix[y*stride+x];
        table[(y+1)*stride+x+1]=table[y*stride+x+1]+acc;
      }
    }
    let score=Infinity,placement;
    for(const w of [k,k+1]){
      const h=2*k+1-w;
      for(let y=0;y+h<=side;y++){
        const p=y*stride,q=(y+h)*stride;
        for(let x=0;x+w<=side;x++){
          const intersection=table[q+x+w]-table[q+x]-table[p+x+w]+table[p+x];
          if(intersection<score){score=intersection;placement=[k,x,y,w,h];}
        }
      }
    }
    tiles.push(placement);
  }
  return tiles.sort((a,b)=>a[0]-b[0]);
}

if(process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url){
  const catalog=new URL("../n51-diagonal/macro52-two-physical-square-witnesses.json",import.meta.url);
  const tiles=JSON.parse(readFileSync(fileURLToPath(catalog),"utf8")).controls.find(t=>t.side===224).tiles;
  const first=new Set(tiles.map(t=>t[0]));
  const labels=Array.from({length:96},(_,i)=>i+1).filter(k=>!first.has(k));
  const seed=Number(process.argv[2]??2459746),trials=Number(process.argv[3]??500);
  const partial=packComplement(504,labels,{seed,trials});
  const order=partial.omitted.slice().sort((a,b)=>b-a);
  let full=completeSeed(504,partial.tiles,order);
  for(let k=0;k<6;k++)full=coordinateCut(504,full,k%2?"x":"y",30).tiles;
  console.log(JSON.stringify({seed,trials,partial,all_labels:full,overlap:overlap(full)}));
}
