import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {enumerateLevelGraphs} from "../paired-complements/minimum_domino_order.mjs";
import {recoverCoordinates} from "./rectangle_interval_squares.mjs";

/** The interior Dirichlet matrix is positive definite: Bareiss–Jordan needs
 * no pivot swap. The resulting left block is det(A) I, the right is adj(A).
 * All arithmetic is integral. Unsafe intermediate products are rejected.
 */
export function adjugate(matrix) {
  const n=matrix.length;
  if(!n)return {det:1,adj:[]};
  const a=matrix.map((row,i)=>row.concat(Array.from({length:n},(_,j)=>Number(i===j))));
  let previous=1;
  for(let p=0;p<n;p++){
    const pivot=a[p][p];
    if(!Number.isSafeInteger(pivot)||pivot<=0)throw Error("Nonpositive Dirichlet pivot");
    for(let i=0;i<n;i++)if(i!==p){
      const off=a[i][p];
      for(let j=0;j<2*n;j++)if(j!==p){
        const left=pivot*a[i][j],right=off*a[p][j],d=(left-right)/previous;
        if(![left,right,left-right,d].every(Number.isSafeInteger))throw Error("Inexact Dirichlet elimination");
        a[i][j]=d;
      }
      a[i][p]=0;
    }
    previous=pivot;
  }
  return {det:previous,adj:a.map(row=>row.slice(n))};
}

/** Solve KCL for widths height+sign on this ordered graph. If S is the
 * outer height (the outer width is widthScale * S - frameGap), the interior heights are (slope*S + offset)/det.
 * The top equation then either selects a single S, contradicts, or permits
 * a one-parameter electrical family. Drawability is tested separately.
 */
export function solveOblongGraph(levels,edges,maximumLabel,emit,stats,frameGap=0,maximumWidth=null,widthScale=1,freeAspect=false) {
  if (freeAspect && (maximumWidth === null || maximumLabel === null || frameGap !== 0))
    throw Error("Free aspect enumeration requires finite dimensions and labels");
  const count=edges.length,top=levels-1,h=top-1;
  const incoming=Array.from({length:levels},()=>[]),outgoing=Array.from({length:levels},()=>[]);
  const mat=Array.from({length:h},()=>Array(h).fill(0)),topEdges=Array(h).fill(0);
  for(let e=0;e<count;e++){
    const [u,v]=edges[e];incoming[v].push(e);outgoing[u].push(e);
    if(u>0)mat[u-1][u-1]++;
    if(v<top)mat[v-1][v-1]++;
    if(u>0&&v<top){mat[u-1][v-1]--;mat[v-1][u-1]--;}
    if(u>0&&v===top)topEdges[u-1]++;
  }
  const {det,adj}=adjugate(mat),slope=[0,...adj.map(row=>row.reduce((a,c,j)=>a+c*topEdges[j],0)),det];
  const force=Array.from({length:levels},(_,v)=>edges.map(([u,w])=>
    v===0||v===top?0:(u&&u<top?adj[v-1][u-1]:0)-(w<top?adj[v-1][w-1]:0)));
  const topCoefficient=(incoming[top].length-widthScale)*det-incoming[top].reduce((a,e)=>a+slope[edges[e][0]],0);
  if(!topCoefficient)stats.degenerateGraphs++;
  const sign=new Int8Array(count),neighbors=Array.from({length:count},()=>[]),fixed=new Int8Array(count);
  const opposite=(i,j)=>{neighbors[i].push(j);neighbors[j].push(i);};
  for(let i=0;i<count-1;i++){
    if(edges[i][0]===edges[i+1][0]&&edges[i][1]===edges[i+1][1]){
      fixed[i]=-1;fixed[i+1]=1;opposite(i,i+1);
    }
  }
  for(let v=1;v<top;v++)if(incoming[v].length===1&&outgoing[v].length===1)opposite(incoming[v][0],outgoing[v][0]);
  if(incoming[top].length===1&&outgoing[0].length===1&&incoming[top][0]!==outgoing[0][0])opposite(incoming[top][0],outgoing[0][0]);
  const parity=new Int8Array(count),groups=[];
  for(let r=0;r<count;r++)if(!parity[r]){
    let pinned=0;const todo=[r];parity[r]=1;
    for(let i=0;i<todo.length;i++){
      const e=todo[i];
      if(fixed[e]){const wanted=parity[e]*fixed[e];if(pinned&&pinned!==wanted)return;pinned=wanted;}
      for(const t of neighbors[e]){
        if(!parity[t]){parity[t]=-parity[e];todo.push(t);}
        else if(parity[t]===parity[e])return;
      }
    }
    groups.push({edges:todo,choices:pinned?[pinned]:[-1,1]});
  }
  const areaBound=maximumLabel===null?Infinity:Math.floor((frameGap+Math.sqrt(frameGap**2+4*widthScale*count*maximumLabel*(maximumLabel+1)))/(2*widthScale));
  const maxSide=freeAspect ? maximumWidth : Math.min(areaBound,maximumWidth===null?Infinity:Math.floor((maximumWidth+frameGap)/widthScale));
  function solve(){
    stats.orientations++;
    const offset=force.map(row=>row.reduce((z,c,j)=>z+c*sign[j],0));
    const rhs=incoming[top].reduce((z,e)=>z+offset[edges[e][0]]-det*sign[e],-frameGap*det);
    if(!freeAspect&&!topCoefficient&&rhs)return;
    let first,last;
    if(freeAspect||!topCoefficient){
      stats.affineOrientations++;
      let low=1+frameGap,high=Infinity;
      function atLeast(m,c,threshold){
        if(m>0)low=Math.max(low,Math.ceil((threshold-c)/m));
        else if(m<0)high=Math.min(high,Math.floor((threshold-c)/m));
        else if(c<threshold)high=0;
      }
      for(let v=1;v<levels;v++)atLeast(slope[v]-slope[v-1],offset[v]-offset[v-1],det);
      const signatures=new Set();
      for(let i=0;i<count;i++){
        const [u,v]=edges[i],m=slope[v]-slope[u],c=offset[v]-offset[u]+Math.min(0,sign[i])*det;
        atLeast(m,c,det);
        if(freeAspect)atLeast(-m,-c,-det*maximumLabel);
        const key=m+"/"+c;if(signatures.has(key))return;signatures.add(key);
      }
      if(high<low)return;
      if(freeAspect)high=Math.min(high,maxSide);
      if(high===Infinity){
        let residue=null;
        for(let r=0;r<det;r++)if(slope.every((m,j)=>(m*r+offset[j])%det===0)){residue=r;break;}
        if(residue===null)return;
        stats.unbounded.push({edges:edges.map(r=>r.slice()),sign:Array.from(sign),slope,offset,det,low,residue});
      }else stats.largestExceptional=Math.max(stats.largestExceptional,high);
      first=low;last=Math.min(high,maxSide);
      // The global result retains the entire affine system as unresolved. A
      // numerical label cap is the separate finite, exactly enumerated mode.
      if(last===Infinity)return;
    }else {first=last=rhs/topCoefficient;if(!Number.isInteger(first)||first<1+frameGap||first>maxSide)return;}
    for(let side=first;side<=last;side++){
      const y=slope.map((m,j)=>(m*side+offset[j])/det);
      if(y.some((v,j)=>!Number.isInteger(v)||(j&&v<=y[j-1])))continue;
      const strips=edges.map(([u,v],e)=>{const h=y[v]-y[u],w=h+sign[e];return [Math.min(h,w),y[u],w,h]});
      const labels=strips.map(s=>s[0]);
      if(labels.some(k=>k<1||(maximumLabel!==null&&k>maximumLabel))||new Set(labels).size!==count)continue;
      const width = freeAspect ? incoming[top].reduce((sum,e) => sum + strips[e][2], 0) : widthScale*side-frameGap;
      if(freeAspect && (width > maximumWidth || width > side))continue;
      if(strips.reduce((a,r)=>a+r[2]*r[3],0)!==side*width)throw Error("KCL did not match area");
      stats.distinctIntegral++;
      emit({side:width,height:side,levels:y,strips,affine:!topCoefficient});
    }
  }
  function choose(i){
    if(i===groups.length){solve();return;}
    for(const b of groups[i].choices){
      for(const e of groups[i].edges)sign[e]=b*parity[e];
      choose(i+1);
    }
  }
  choose(0);
}

export function oblongCatalogue(order,maximumLabel,onlyLevel=null,frameGap=0,maximumWidth=null,widthScale=1) {
  if (widthScale !== 1 && (widthScale !== 2 || frameGap !== 0)) throw Error("Unsupported outer aspect ratio");
  if (frameGap !== 0 && frameGap !== 1) throw Error("Unsupported frame gap");
  if (maximumWidth !== null && (!Number.isSafeInteger(maximumWidth) || maximumWidth < 1 || maximumWidth > 10000)) throw Error("Unsupported frame width");
  if(maximumLabel!==null&&(!Number.isSafeInteger(maximumLabel)||maximumLabel<1||maximumLabel>1000))throw Error("Unsupported label bound");
  const stats={graphs:0,degenerateGraphs:0,orientations:0,affineOrientations:0,
    distinctIntegral:0,drawingChecks:0,drawingNodes:0,unbounded:[],largestExceptional:0};
  const positives=new Map();
  const byLevels=enumerateLevelGraphs(order,(levels,edges)=>{
    stats.graphs++;
    solveOblongGraph(levels,edges,maximumLabel,candidate=>{
      const mask=candidate.strips.reduce((a,r)=>a|(1n<<BigInt(r[0]-1)),0n).toString(16);
      if(positives.has(mask))return;
      const [tiles,nodes]=recoverCoordinates(candidate.side,candidate.height,candidate.strips);
      stats.drawingChecks++;stats.drawingNodes+=nodes;
      if(tiles)positives.set(mask,{mask,side:candidate.side,tiles,affine:candidate.affine,levels:candidate.levels});
    },stats,frameGap,maximumWidth,widthScale);
  },onlyLevel);
  return {order,maximumLabel,complete:maximumWidth!==null||maximumLabel!==null||stats.unbounded.length===0,byLevels,stats,positives:[...positives.values()]};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [n,m,out,level,gap,width,scale]=process.argv.slice(2);
  const r=oblongCatalogue(Number(n),m==="all"?null:Number(m),level===undefined||level==="all"?null:Number(level),Number(gap??0),width===undefined?null:Number(width),Number(scale??1));
  fs.writeFileSync(out,JSON.stringify(r,null,2)+"\n");
}
