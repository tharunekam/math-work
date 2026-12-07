import {readFileSync} from "node:fs";

function relaxGeometry(base,missing,free,side,limit){
 const labels=base.map(t=>t[0]).concat(missing);
 const n=labels.length,all=(1<<n)-1, fixed=new Set(base.filter(t=>!free.includes(t[0])).map(t=>t[0]));
 const XP=Array(n).fill(0),YP=Array(n).fill(0),XS=Array(n).fill(0),YS=Array(n).fill(0);
 const ahead=(p,q,dim)=>p[dim]+p[dim+2]<=q[dim];
 for(let i=0;i<base.length;i++)for(let j=0;j<base.length;j++)if(i!==j&&fixed.has(labels[i])&&fixed.has(labels[j])){
  const a=base[i],b=base[j],h=ahead(a,b,1),v=ahead(a,b,2);
  if(h&&!v&&!ahead(b,a,2)){XS[i]|=1<<j;XP[j]|=1<<i;}
  if(v&&!h&&!ahead(b,a,1)){YS[i]|=1<<j;YP[j]|=1<<i;}
 }
 const topo=dim=>labels.map((_,i)=>i).sort((a,b)=>(base[a]?.[dim]??0)-(base[b]?.[dim]??0));
 const orderX=topo(1),orderY=topo(2),x=new Int16Array(n),y=new Int16Array(n),W=new Int16Array(n),H=new Int16Array(n);
 const skyline=new Int16Array(side),memo=new Map([[0,1n]]),bits=Array.from({length:side+1},(_,i)=>1n<<BigInt(i)),clip=(bits[side]<<1n)-1n;
 function spans(m){if(memo.has(m))return memo.get(m);const b=m&-m,k=labels[31-Math.clz32(b)],t=spans(m^b),u=(t|t<<BigInt(k)|t<<BigInt(k+1))&clip;memo.set(m,u);return u;}
 function axisBounds(ord,arr,pred,succ,extent,rem,lo,hi){
   for(let i=0;i<n;i++){const z=ord[i];let L=0,ss=pred[z];while(ss){const b=ss&-ss,j=31-Math.clz32(b);ss^=b;L=Math.max(L,lo[j]+((rem&(1<<j))?labels[j]:extent[j]));}
    if(!(rem&(1<<z))){if(arr[z]<L)return false;L=arr[z];}lo[z]=L;
   }
   for(let i=n-1;i>=0;i--){const z=ord[i];let R=side,ss=succ[z];while(ss){const b=ss&-ss,j=31-Math.clz32(b);ss^=b;R=Math.min(R,hi[j]);}
    const unplaced=!!(rem&(1<<z));R-=unplaced?labels[z]:extent[z];if(!unplaced){if(arr[z]>R)return false;R=arr[z];}
    hi[z]=R;if(lo[z]>R)return false;
   }
   return true;
 }
 const order=labels.map((_,i)=>i).sort((a,b)=>labels[b]-labels[a]);
 let nodes=0,deep=0,capped=false,answer=null;
 function dfs(rem,depth){
  if(++nodes>limit){capped=true;return false;}deep=Math.max(deep,depth);
  if(!rem){if(!skyline.every(t=>t===side))throw Error("area inconsistency");answer=labels.map((k,i)=>[k,x[i],y[i],W[i],H[i]]);return true;}
  const reach=spans(rem);let Y=side,X=0,last=-1;
  for(let i=0;i<side;i++){const h=skyline[i];if(h!==last){if(!(reach&bits[side-h]))return false;last=h;}if(h<Y){Y=h;X=i;}}
  let stop=X;while(stop<side&&skyline[stop]===Y)stop++;
  if(!(reach&bits[stop-X]))return false;
  const xl=new Int16Array(n),yl=new Int16Array(n),xh=new Int16Array(n),yh=new Int16Array(n);
  if(!axisBounds(orderX,x,XP,XS,W,rem,xl,xh)||!axisBounds(orderY,y,YP,YS,H,rem,yl,yh))return false;
  for(const z of order){
   const bit=1<<z,k=labels[z];if(!(rem&bit)||(YP[z]&rem)||X<xl[z]||Y<yl[z]||X>xh[z]||Y>yh[z])continue;
   for(let w=k;w<=k+1;w++){const h=2*k+1-w;if(X+w>stop||Y+h>side)continue;
    x[z]=X;y[z]=Y;W[z]=w;H[z]=h;skyline.fill(Y+h,X,X+w);
    if(dfs(rem^bit,depth+1))return true;skyline.fill(Y,X,X+w);if(capped)return false;
   }
  }
  return false;
 }
 dfs(all,0);return{nodes,depth:deep,capped,solution:answer};
}

function validateCells(rows,labels,side){
 const seen=[...rows.map(t=>t[0])].sort((a,b)=>a-b);if(seen.join()!==labels.slice().sort((a,b)=>a-b).join())throw Error("labels");
 const cells=new Uint8Array(side*side);
 for(const [k,x,y,w,h] of rows){if(![k,x,y,w,h].every(Number.isInteger)||x<0||y<0||x+w>side||y+h>side||Math.min(w,h)!==k||Math.max(w,h)!==k+1)throw Error("bounds");
  for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*side+i]++)throw Error("overlap");}
 if(cells.some(v=>v!==1))throw Error("hole");return cells.length;
}

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),"utf8"));
const expected=read("relaxed-contact-results.json"),base=read("near-134-packed.json").exact134.placed;
const controls=[];
for(const a of read("n39-six-anchor-label-trades.json").positiveAnchors){
 const records=[];
 for(const relaxed of [false,true]){
  const tot=a.tiles,missing=relaxed?[tot.at(-1)[0]]:[],known=relaxed?tot.slice(0,-1):tot;
  const free=relaxed?[known[1][0],known[4][0],known[7][0]]:[];
  const z=relaxGeometry(known,missing,free,58,70000);
  if(z.capped||!z.solution)throw Error("control failed");
  records.push({relaxed,nodes:z.nodes,cells:validateCells(z.solution,tot.map(t=>t[0]),58)});
 }
 controls.push([a.mask,records]);
}
if(JSON.stringify(controls)!==JSON.stringify(expected.controls))throw Error("control mismatch");
for(const group of expected.groups){
 const d=group.d;
 let cases=0,total=0,worst=0,deep=0;const cap=[];
 function choose(start,list){
  if(list.length===d){const z=relaxGeometry(base,[21],list,134,70000);
   cases++;total+=z.nodes;worst=Math.max(worst,z.nodes);deep=Math.max(deep,z.depth);
   if(z.capped)cap.push(list.slice());if(z.solution)throw Error("positive candidate "+JSON.stringify(z.solution));return;
  }
  for(let i=start;i<=base.length-d+list.length;i++){list.push(base[i][0]);choose(i+1,list);list.pop();}
 }
 choose(0,[]);
 if(JSON.stringify({d,cases,total,worst,deep,cap})!==JSON.stringify(group))throw Error("group mismatch");
 console.log(JSON.stringify(group));
}
