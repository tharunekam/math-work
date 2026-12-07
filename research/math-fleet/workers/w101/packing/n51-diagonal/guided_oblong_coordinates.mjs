import fs from "node:fs";
import {pathToFileURL} from "node:url";

export function improveBoard(side,K,initial,opt){
  const tileKind = opt.tileKind ?? "oblong";
  if (!["oblong", "domino"].includes(tileKind)) throw Error("unknown rectangle family");
  const longer = k => tileKind === "domino" ? 2*k : k+1;
  if(side>1024||K.length>126)throw Error("board bounds");
  const n=K.length, st=side+1, G=new Int32Array(st*st), I=new Int32Array(st*st);
  let state=opt.seed>>>0;function rnd(){state=(Math.imul(state,1664525)+1013904223)>>>0;return state/4294967296;}
  const pos=Array(n).fill(null), weights=Array.from({length:n},()=>new Float32Array(n).fill(1)), kind=K.map(k=>[k,longer(k)]),
    ages=new Int32Array(n),touch=Array.from({length:n},()=>new Int16Array(n));
  let best=-1,bestT=null,bestSafe=null,bestArea=-1,bestSteps=0,moves=0,vacantArea=side*side;
  const rootMap=new Map(initial.map(t=>[t[0],t]));
  for(let j=0;j<n;j++)if(rootMap.has(K[j]))pos[j]=rootMap.get(K[j]).slice();
  function overlap(a,b){const w=Math.min(a[1]+a[3],b[1]+b[3])-Math.max(a[1],b[1]),h=Math.min(a[2]+a[4],b[2]+b[4])-Math.max(a[2],b[2]);return w>0&&h>0?w*h:0;}
  const hold=opt.fixed?new Set(opt.fixed):new Set();
  function field(j){
    G.fill(0);
    for(let p=0;p<n;p++)if(p!==j&&pos[p]){const [,x,y,w,h]=pos[p],q=Math.round(weights[j][p]*16);
      G[y*st+x]+=q;G[y*st+x+w]-=q;G[(y+h)*st+x]-=q;G[(y+h)*st+x+w]+=q;}
    I.fill(0);const col=new Int32Array(side);
    for(let y=0;y<side;y++){let sum=0,ix=y*st,ix2=ix+st;for(let x=0;x<side;x++){col[x]+=G[ix+x];sum+=col[x];I[ix2+x+1]=I[ix+x+1]+I[ix2+x]-I[ix+x]+sum;}}
  }
  function candidates(j,noise,mode){
    field(j);const k=K[j],prev=pos[j];let chosen=null,v=Infinity,ways=0;
    for(let f=0;f<(opt.rotateLargest || j+1<n ? 2 : 1);f++){
      const w=kind[j][f],h=kind[j][1-f],margin=(opt.pairAway&&k<=2)?1:0,xb=side-w-margin,yb=side-h-margin;
      let xs=Array.from({length:xb-margin+1},(_,i)=>i+margin),ys=Array.from({length:yb-margin+1},(_,i)=>i+margin);
      if(mode==="events"){
        let xx=new Set([margin,xb]),yy=new Set([margin,yb]);
        for(let p=0;p<n;p++)if(p!==j&&pos[p]){let [,x,y,ww,hh]=pos[p];for(let a of [x-w,x,x+ww-w,x+ww])if(a>=margin&&a<=xb)xx.add(a);
          for(let b of [y-h,y,y+hh-h,y+hh])if(b>=margin&&b<=yb)yy.add(b);}
        xs=[...xx];ys=[...yy];
      }
      for(const y of ys){const a=y*st,b=(y+h)*st;for(const x of xs){
        const cost=I[b+x+w]-I[b+x]-I[a+x+w]+I[a+x];
        if(prev&&x===prev[1]&&y===prev[2]&&w===prev[3]&&opt.mustMove)continue;
        if(cost<v){v=cost;ways=1;chosen=[k,x,y,w,h];}
        else if(cost===v&&rnd()<1/(++ways))chosen=[k,x,y,w,h];
      }}
    }return chosen;
  }
  const missing=Array.from({length:n},(_,i)=>i).filter(j=>!pos[j]).sort((a,b)=>K[b]-K[a]);
  for(const j of missing)pos[j]=candidates(j,0,"events");
  function analyze(){
    let total=0;const c=new Float64Array(n),pairs=[];
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const o=overlap(pos[i],pos[j]);if(o){total+=o;c[i]+=o*weights[i][j];c[j]+=o*weights[j][i];pairs.push([i,j,o]);}}
    return {total,c,pairs};
  }
  function saveSafe(pairs){
    const edges=pairs.map(a=>a.slice(0,2)),gone=new Uint8Array(n);
    let bestCost=Infinity,bestGone=[];
    function cover(cost){
      if(cost>=bestCost)return;let e=edges.find(([a,b])=>!gone[a]&&!gone[b]);if(!e){bestCost=cost;bestGone=Array.from(gone);return;}
      let [a,b]=e;if(K[a]>K[b])[a,b]=[b,a];
      gone[a]=1;cover(cost+K[a]*longer(K[a]));gone[a]=0;gone[b]=1;cover(cost+K[b]*longer(K[b]));gone[b]=0;
    }
    cover(0);if(side*side-bestCost>bestArea){bestArea=side*side-bestCost;bestSafe=pos.filter((t,j)=>!bestGone[j]).map(t=>t.slice());}
  }
  let lastImprovement=0,stuck=0;
  for(let it=0;it<=opt.steps;it++){
    const {total,c,pairs}=analyze();
    if(best<0||total<best){best=total;bestT=pos.map(t=>t.slice());lastImprovement=it;bestSteps=it;saveSafe(pairs);}
    else if(it%31===0&&pairs.length<14)saveSafe(pairs);
    if(!total||it===opt.steps)break;
    let candidatesList=[];
    for(let j=0;j<n;j++)if(c[j]>0&&!hold.has(K[j]))candidatesList.push(j);
    if(!candidatesList.length)break;
    if(stuck>9||it-lastImprovement>opt.restartAfter){
      if(it-lastImprovement>opt.restartAfter){
        for(let j=0;j<n;j++)pos[j]=bestT[j].slice();
        for(let j=0;j<n;j++)for(let p=0;p<n;p++)weights[j][p]=1+(weights[j][p]-1)*.55;
        lastImprovement=it;
      }
      const sorted=pairs.slice().sort((a,b)=>b[2]/weights[b[0]][b[1]]-a[2]/weights[a[0]][a[1]]);
      for(const [i,j] of sorted.slice(0,Math.max(1,Math.ceil(sorted.length*.35)))){
        weights[i][j]+=1.8;weights[j][i]=weights[i][j];
      }
      // Periodically dislodge a second tile bordering the contested region.
      if(rnd()<.28){
        const a=sorted[0];const u=pos[a[Math.floor(rnd()*2)]],near=[];
        for(let q=0;q<n;q++)if(!hold.has(K[q])){
          const t=pos[q],dx=Math.max(0,Math.max(u[1]-t[1]-t[3],t[1]-u[1]-u[3])),
            dy=Math.max(0,Math.max(u[2]-t[2]-t[4],t[2]-u[2]-u[4]));
          if(dx+dy<=4)near.push(q);
        }
        if(near.length)candidatesList=near;
      }
      stuck=0;
    }
    let selected=-1,score=-Infinity;
    for(const j of candidatesList){const v=(c[j]+1)*(0.1+1.5*rnd())*(.5+Math.min(26,it-ages[j])/18);
      if(v>score){score=v;selected=j;}}
    const old=pos[selected],newPos=candidates(selected,0,opt.mode??"events");ages[selected]=it;
    if(!newPos)break;
    pos[selected]=newPos;moves++;
    const m=analyze().total;if(m>=total)stuck++;else stuck=Math.max(0,stuck-2);
  }
  const cells=new Uint8Array(side*side);for(const [k,x,y,w,h] of bestSafe){
    if(!(w===k&&h===longer(k)||w===longer(k)&&h===k)||x<0||y<0||x+w>side||y+h>side)throw Error("bad placement");
    for(let r=y;r<y+h;r++)for(let c=x;c<x+w;c++){if(cells[r*side+c])throw Error("partial overlap");cells[r*side+c]=1;}
  }
  if(cells.reduce((a,b)=>a+b,0)!==bestArea||new Set(bestSafe.map(t=>t[0])).size!==bestSafe.length)throw Error("bad partial area");
  const cv=new Uint8Array(side*side);for(const [k,x,y,w,h] of bestT)for(let r=y;r<y+h;r++)for(let c=x;c<x+w;c++)cv[r*side+c]++;
  vacantArea=cv.filter(n=>!n).length;
  if(best===0&&(vacantArea||bestArea!==side*side))throw Error("false full packing");
  return {bestOverlap:best,bestAt:bestSteps,moves,vacantArea,bestAll:bestT,safeArea:bestArea,safeTiles:bestSafe};
}

export function separateRectangles(side,K,input,opt){
  const n=K.length,T=input.map(t=>t.slice()).sort((a,b)=>a[0]-b[0]);
  const tileKind=opt.tileKind ?? "oblong";
  if(!["oblong","domino"].includes(tileKind))throw Error("unknown rectangle family");
  const longer=k=>tileKind==="domino"?2*k:k+1;
  if(n>126||T.length!==n||T.some((t,j)=>t[0]!==K[j]))throw Error("bad inventory");
  const wide=n>=31, one=wide?1n:1;
  const bits=K.map((_,j)=>wide?1n<<BigInt(j):1<<j);
  const bitNumbers=wide?new Map(bits.map((b,j)=>[b,j])):null;
  const row=()=>wide?Array(n).fill(0n):new Int32Array(n);
  let rndState=opt.seed>>>0;const rnd=()=>{rndState=(Math.imul(rndState,1664525)+1013904223)>>>0;return rndState/4294967296;};
  const margin=K.map(k=>opt.pairAway&&k<=2?1:0);let bestGap=Infinity,best=null,exact=null;
  const stats={trials:0,exhausted:0,limited:0,nodes:0,forced:0,failedAtRoot:0};
  const bitIndex=b=>wide?bitNumbers.get(b):31-Math.clz32(b);
  for(let tr=0;tr<opt.trials;tr++){stats.trials++;
    let A=T.map(t=>t.slice()),jitter=opt.jitter||0;
    if(tr||opt.perturbFirst){for(let j=0;j<n;j++){const a=A[j];
      if((opt.rotateLargest||j+1<n)&&rnd()<(opt.rotationProb??0)){[a[3],a[4]]=[a[4],a[3]];}
      a[1]=Math.max(margin[j],Math.min(side-a[3]-margin[j],a[1]+Math.round((2*rnd()-1)*jitter)));
      a[2]=Math.max(margin[j],Math.min(side-a[4]-margin[j],a[2]+Math.round((2*rnd()-1)*jitter)));
    }}
    const topo=[0,1].map(d=>Array.from({length:n},(_,i)=>i).sort((a,b)=>2*(A[a][d+1]-A[b][d+1])+A[a][d+3]-A[b][d+3]||a-b)),
      rank=topo.map(t=>{let r=new Int8Array(n);t.forEach((j,i)=>r[j]=i);return r;}),
      sizes=[A.map(t=>t[3]),A.map(t=>t[4])], edges=[row(),row()];
    function link(E,d,i,j){if(rank[d][i]>rank[d][j])[i,j]=[j,i];E[d][i]|=bits[j];}
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const a=A[i],b=A[j],gap=[0,1].map(d=>Math.max(a[d+1]-b[d+1]-b[d+3],b[d+1]-a[d+1]-a[d+3]));
      if(Math.max(...gap)<0||rnd()<(opt.release??0))continue;
      let d=gap[0]<0?1:gap[1]<0?0:rnd()<.5?0:1;link(edges,d,i,j);
    }
    let nodes=0,cut=false;
    function propagate(E){
      const C=[null,null];
      for(let d=0;d<2;d++){
        const low=new Int16Array(margin),tail=Int16Array.from(K,(_,i)=>sizes[d][i]+margin[i]),reach=row(),coord=new Int16Array(n),sz=sizes[d],ord=topo[d],e=E[d];
        for(let ii=0;ii<n;ii++){const i=ord[ii];for(let q=e[i];q;q&=q-one){const j=bitIndex(q&-q);low[j]=Math.max(low[j],low[i]+sz[i]);}}
        for(let ii=n-1;ii>=0;ii--){const i=ord[ii];let z=e[i];for(let q=e[i];q;q&=q-one){const j=bitIndex(q&-q);tail[i]=Math.max(tail[i],sz[i]+tail[j]);z|=reach[j];}reach[i]=z;if(low[i]+tail[i]>side)return null;}
        coord.set(low);
        for(let ii=0;ii<n;ii++){const i=ord[ii];coord[i]=Math.max(coord[i],Math.min(A[i][d+1],side-tail[i]));for(let q=e[i];q;q&=q-one){const j=bitIndex(q&-q);coord[j]=Math.max(coord[j],coord[i]+sz[i]);}}
        C[d]={low,tail,reach,coord};
      }return C;
    }
    function go(E){
      if(++nodes>opt.cap){cut=true;return false;}stats.nodes++;
      const C=propagate(E);if(!C)return false;let forced=0,branch=null,smallest=Infinity,overlapSum=0;
      for(let i=0;i<n;i++)for(let j=0;j<i;j++){
        const u=[0,1].map(d=>rank[d][i]<rank[d][j]?i:j),v=[0,1].map(d=>u[d]===i?j:i);
        if((C[0].reach[u[0]]&bits[v[0]])||(C[1].reach[u[1]]&bits[v[1]]))continue;
        const slack=[0,1].map(d=>side-C[d].low[u[d]]-sizes[d][u[d]]-C[d].tail[v[d]]);
        if(slack[0]<0&&slack[1]<0)return false;
        if(slack[0]<0||slack[1]<0){link(E,slack[0]<0?1:0,i,j);forced++;continue;}
        const gaps=[0,1].map(d=>Math.max(C[d].coord[i]-C[d].coord[j]-sizes[d][j],C[d].coord[j]-C[d].coord[i]-sizes[d][i]));
        if(gaps[0]>=0||gaps[1]>=0)continue;
        overlapSum+=gaps[0]*gaps[1];
        const score=Math.min(...slack)+.04*Math.max(...slack)+rnd()*.2;
        if(score<smallest){smallest=score;const preference=gaps[0]===gaps[1]?Number(rnd()<.5):Number(gaps[1]>gaps[0]);branch=[i,j,preference];}
      }
      if(forced){stats.forced+=forced;return go(E);}
      if(overlapSum<bestGap){bestGap=overlapSum;best=K.map((k,j)=>[k,C[0].coord[j],C[1].coord[j],sizes[0][j],sizes[1][j]]);}
      if(!branch){exact=best;return true;}
      for(const d of [branch[2],1-branch[2]]){let E2=[E[0].slice(),E[1].slice()];link(E2,d,branch[0],branch[1]);if(go(E2))return true;if(cut)break;}
      return false;
    }
    if(go(edges))break;
    if(nodes===1)stats.failedAtRoot++;if(cut)stats.limited++;else stats.exhausted++;
  }
  let witness=null;if(exact){const cells=new Uint8Array(side*side);
    for(let [k,x,y,w,h] of exact){if(x<0||y<0||x+w>side||y+h>side||!(w===k&&h===longer(k)||w===longer(k)&&h===k))throw Error("bad witness");
      for(let i=y;i<y+h;i++)for(let j=x;j<x+w;j++){if(cells[i*side+j])throw Error("overlap");cells[i*side+j]=1;}}
    if(cells.includes(0))throw Error("gap");witness=exact;
  }
  return {stats,bestGap,best,witness};
}

if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  const [file,seed,steps]=process.argv.slice(2),d=JSON.parse(fs.readFileSync(file,"utf8"));
  console.log(JSON.stringify(improveBoard(d.side,d.allLabels,d.placed,{seed:Number(seed),steps:Number(steps),pairAway:true,restartAfter:300,mode:"events"})));
}
