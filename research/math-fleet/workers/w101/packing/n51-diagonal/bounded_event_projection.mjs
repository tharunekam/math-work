// Exact one-axis start-coordinate windows, with the other axis unrestricted.
// Each still-unplaced tile forced to meet a future row contributes at least
// its shorter width. Optional tiles are tested by exact signed-width subset
// sums. Only projection-dead histories are memoized. After each successful
// complete projection, an exact bottom-left skyline search recovers geometry.
import fs from "node:fs";
import {pathToFileURL} from "node:url";

function recover(width,height,sched){const col=new Uint16Array(width),out=[],dead=new Set,work={nodes:0};function go(rem){work.nodes++;if(!rem)return true;let y=height,x=0;for(let c=0;c<width;c++)if(col[c]<y){y=col[c];x=c;}let e=x+1;while(e<width&&col[e]===y)e++;const key=rem+':'+String.fromCharCode(...col);if(dead.has(key))return false;for(let m=rem;m;m&=m-1){const b=m&-m,i=31-Math.clz32(b),[k,start,w,h]=sched[i];if(start!==y||x+w>e)continue;for(let c=x;c<x+w;c++)col[c]+=h;out.push([k,x,y,w,h]);if(go(rem^b))return true;out.pop();for(let c=x;c<x+w;c++)col[c]-=h;}dead.add(key);return false;}const found=go(2**sched.length-1);return [found?out:null,work.nodes];}
export function windowAxis(side,initial,radius,options={}){
 const T=initial.slice().sort((a,b)=>b[0]-a[0]),ks=T.map(t=>t[0]),n=ks.length,full=n===32?-1:2**n-1;
 if(n>32||new Set(ks).size!==n||ks.reduce((s,k)=>s+k*(k+1),0)!==side*side)throw Error("inventory or area");
 const offset=options.axis==="x"?1:2, low=T.map(t=>Math.max(0,t[offset]-radius)),high=T.map(t=>Math.min(side-t[0],t[offset]+radius));
 const mid=n>>1,lowMask=(1<<mid)-1,top=(2n<<BigInt(side))-1n,sh=Array.from({length:side+1},(_,j)=>BigInt(side-j));
 function table(A,rev){const v=Array(1<<A.length);v[0]=rev?1n<<BigInt(side):1n;
  for(let m=1;m<v.length;m++){const b=m&-m,k=BigInt(A[31-Math.clz32(b)]),a=v[m^b];v[m]=rev?a|(a>>k)|(a>>(k+1n)):(a|(a<<k)|(a<<(k+1n)))&top;}return v;}
 const L=table(ks.slice(0,mid),false),R=table(ks.slice(mid),true),possible=(m,a)=>a>=0&&a<=side&&!!(L[m&lowMask]&(R[m>>>mid]>>sh[a]));
 const eligible=new Int32Array(side),expired=new Int32Array(side),active=new Int32Array(side);
 for(let y=0;y<side;y++)for(let j=0;j<n;j++){
  const m=1<<j;if(low[j]<=y&&y<=high[j])eligible[y]|=m;if(high[j]<y)expired[y]|=m;
  if(low[j]<=y&&y<high[j]+ks[j]+1)active[y]|=m;
 }
 const due=new Int32Array(side),force=Array.from({length:side},()=>new Int32Array(side)),sumLo=new Int16Array(1<<mid),sumHi=new Int16Array(1<<(n-mid)),cntLo=new Uint8Array(sumLo.length),cntHi=new Uint8Array(sumHi.length);
 for(let j=0;j<n;j++)if(high[j]<side)due[high[j]]|=1<<j;
 for(let y=0;y<side;y++)for(let j=0;j<n;j++)for(let i=Math.max(y,high[j]);i<Math.min(side,Math.max(low[j],y)+ks[j]);i++)force[y][i]|=1<<j;
 for(const [ar,ct,o] of [[sumLo,cntLo,0],[sumHi,cntHi,mid]])for(let m=1;m<ar.length;m++){const v=m&-m;ar[m]=ar[m^v]+ks[o+31-Math.clz32(v)];ct[m]=ct[m^v]+1;}
 const sumK=m=>sumLo[m&lowMask]+sumHi[m>>>mid],numK=m=>cntLo[m&lowMask]+cntHi[m>>>mid];
 const trace=[],end=new Uint16Array(side+1),dead=new Set(),cap=options.cap??1000000;let nodes=0,pruned=0,complete=0,recoverNodes=0,fullBottoms=0,memoHits=0,witness=null,limited=false;
 function fill(y,gap,rem,first){
  if(!gap){if(y===0)fullBottoms++;return event(y,rem);}
  if(first>=n)return false;
  const avail=eligible[y]&rem&(-1<<first),urgent=rem&due[y];
  if((urgent&~avail)||sumK(urgent)>gap||!possible(avail,gap))return false;
  for(let q=avail;q;q&=q-1){const bit=q&-q,j=31-Math.clz32(bit),k=ks[j];
   for(let w=k;w<=k+1;w++){const h=2*k+1-w;if(w>gap||y+h>side)continue;
    trace.push([k,y,w,h]);end[y+h]+=w;if(fill(y,gap-w,rem^bit,j+1))return true;end[y+h]-=w;trace.pop();if(limited)return false;
   }
  }return false;
 }
 function event(y,rem){
  if(++nodes>cap){limited=true;return false;}
  let yy=y+1;while(yy<side&&!end[yy])yy++;
  if(yy===side){if(rem||end[side]!==side)return false;complete++;const [got,count]=recover(side,side,trace);recoverNodes+=count;if(got){witness=got;return true;}return false;}
  if(!rem||rem&expired[yy]){pruned++;return false;}
  let sum=0;let previous=-1,lastOptional=-1,lastSum=-1;
  for(let i=yy;i<side;i++){sum+=end[i];const guarantee=rem&force[yy][i],optional=rem&active[i]&~guarantee;
   if(guarantee===previous&&optional===lastOptional&&sum===lastSum)continue;previous=guarantee;lastOptional=optional;lastSum=sum;
   const residual=sum-sumK(guarantee),count=numK(guarantee);let ok=false;
   for(let h=0;h<=count&&h<=residual;h++)if(possible(optional,residual-h)){ok=true;break;}
   if(!ok){pruned++;return false;}
  }
  let key=rem+":"+yy+":";for(let j=yy;j<=side;j++)if(end[j])key+=String.fromCharCode(j,end[j]);
  if(dead.has(key)){memoHits++;return false;}const before=complete;
  const found=fill(yy,end[yy],rem,0);if(!found&&!limited&&before===complete&&dead.size<350000)dead.add(key);return found;
 }
 fill(0,side,full,0);
 if(witness&&offset===1)witness=witness.map(([k,x,y,w,h])=>[k,y,x,h,w]);
 return {axis:options.axis??"y",radius,status:witness?"witness":limited?"partial":"excluded",nodes,pruned,complete,recoverNodes,fullBottoms,memoHits,witness};
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
 const [file,axis,radius,cap]=process.argv.slice(2),d=JSON.parse(fs.readFileSync(file,"utf8"));
 const tiles=d.tiles,side=Math.round(Math.sqrt(tiles.reduce((a,t)=>a+t[0]*(t[0]+1),0)));
 console.log(JSON.stringify(windowAxis(side,tiles,Number(radius),{axis,cap:Number(cap??4500000)})));
}
