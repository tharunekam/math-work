// For fixed sequence-pair orders, a common increasing subsequence gives a
// horizontal chain, and an order-reversing subsequence gives a vertical chain.
// Giving each k by (k+1) oblong its orientation bit f[k], the two feasible
// chain sums are respectively sum(k+f[k]) and sum(k+1-f[k]). The Boolean
// constraints below enumerate all potentially overlong chains. Predecessor
// maxima yield integer coordinates satisfying every precedence edge.
import fs from "node:fs";
import { pathToFileURL } from "node:url";

export function initialOrder(T,reverse){const n=T.length,X=T.map(t=>t[1]+t[3]/2),Y=T.map(t=>t[2]+t[4]/2),rli=Array.from({length:n},(_,i)=>i);
  // Ranking initializes the sequence pair from observed pairwise edge gaps. It permits a pair of nearly touching rectangles to dictate a contact even when the two centers have different offsets.
  const win=Array.from({length:n},()=>new Float32Array(n));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){const gx=Math.abs(X[i]-X[j])-(T[i][3]+T[j][3])/2,gy=Math.abs(Y[i]-Y[j])-(T[i][4]+T[j][4])/2,
    horiz=gx>=gy,forward=horiz?X[i]<X[j]:(reverse?Y[i]>Y[j]:Y[i]<Y[j]),a=forward?i:j,b=forward?j:i;
    win[a][b]=1+Math.min(Math.abs(gx-gy),15)/5;
  }
  let order=rli.slice().sort((i,j)=>X[i]+(reverse?-1:1)*Y[i]-X[j]-(reverse?-1:1)*Y[j]);
  for(let rounds=0;rounds<7;rounds++){let changed=false;
   for(let p=0;p<n;p++){const j=order[p];let gain=0,choice=p,score=0;for(let q=p-1;q>=0;q--){const k=order[q];gain+=win[j][k]-win[k][j];if(gain>score){score=gain;choice=q;}}
    gain=0;for(let q=p+1;q<n;q++){const k=order[q];gain+=win[k][j]-win[j][k];if(gain>score){score=gain;choice=q;}}
    if(choice!==p){order.splice(p,1);order.splice(choice,0,j);changed=true;}}
   if(!changed)break;
  }return order;
 }


export function orientOrder(K,A,B,side,request={}){
 const n=K.length,rank=new Int16Array(n);
 if(!Number.isInteger(side)||side<1||n>32||K.some(k=>!Number.isInteger(k)||k<1)||
    [A,B].some(p=>p.length!==n||new Set(p).size!==n||p.some(j=>!Number.isInteger(j)||j<0||j>=n)))throw Error("invalid order or dimension");
 B.forEach((j,i)=>rank[j]=i);
 const bit=j=>1<<j, pop=q=>{let c=0;for(;q;q&=q-1)c++;return c;};
 const constraints=[], seen=new Set();let impossible=false, enumerated=0;
 for(let d=0;d<2;d++){
  const avail=A.map((j,p)=>A.slice(p+1).filter(i=>d===0?rank[i]>rank[j]:rank[i]<rank[j]));
  const idx=new Int16Array(n);A.forEach((j,p)=>idx[j]=p);
  const maxTail=new Int16Array(n), maxMin=new Int16Array(n);
  for(let p=n-1;p>=0;p--){const j=A[p];let v=0,m=0;for(const k of avail[p]){v=Math.max(v,maxTail[k]);m=Math.max(m,maxMin[k]);}
   maxTail[j]=K[j]+1+v;maxMin[j]=K[j]+m;if(maxMin[j]>side)return {result:"minimum_extent",constraints:0};}
  function visit(j,mask,lo,hi){
   enumerated++;mask|=bit(j);lo+=K[j];hi+=K[j]+1;
   if(lo>side){impossible=true;return;}
   if(hi>side){const id=d+"/"+(mask>>>0)+"/"+(side-lo);
    if(!seen.has(id)){seen.add(id);constraints.push({mask,bound:side-lo,d});}}
   for(const i of avail[idx[j]])if(hi+maxTail[i]>side)visit(i,mask,lo,hi);
  }
  for(const j of A)if(maxTail[j]>side)visit(j,0,0,0);
 }
 if(impossible)return {result:"minimum_extent",constraints:constraints.length};
 constraints.sort((a,b)=>a.bound-b.bound||pop(b.mask)-pop(a.mask));
 let count=0,limited=false;
 function solve(yes,no){
  if(++count>(request.cap??30000)){limited=true;return null;}
  for(;;){let changed=false;
   for(const {mask,bound,d} of constraints){let known=pop(mask&(d?no:yes)),free=mask&~(yes|no);
    if(known>bound)return null;if(known===bound&&free){if(d)yes|=free;else no|=free;changed=true;}}
   if(!changed)break;
  }
  let choice=0,merit=-1,strong=null;const weights=new Float32Array(n);
  for(const {mask,bound,d} of constraints){const free=mask&~(yes|no),sz=pop(free),slack=bound-pop(mask&(d?no:yes));
   if(sz<=slack)continue;const weight=1/(1+slack)*1/(1+sz-slack);
   for(let q=free;q;q&=q-1){const v=31-Math.clz32(q&-q);weights[v]+=weight;}
  }
  for(let j=0;j<n;j++)if(weights[j]>0&&weights[j]>merit){merit=weights[j];choice=bit(j);strong=j;}
  if(!choice)return yes;
  const prefer=request.preferred?.[strong]??0;
  let z=prefer?solve(yes|choice,no):solve(yes,no|choice);if(z!==null||limited)return z;
  return prefer?solve(yes,no|choice):solve(yes|choice,no);
 }
 const yes=solve(0,0);
 if(yes===null)return {result:limited?"limited":"incompatible_orientations",constraints:constraints.length,enumerated,nodes:count};
 const X=new Int16Array(n),Y=new Int16Array(n),F=K.map((k,j)=>Number(!!(yes&bit(j)))),W=K.map((k,j)=>k+F[j]),H=K.map((k,j)=>k+1-F[j]);
 for(let v=0;v<n;v++){const j=A[v];for(let u=0;u<v;u++){const i=A[u];if(rank[i]<rank[j])X[j]=Math.max(X[j],X[i]+W[i]);else Y[j]=Math.max(Y[j],Y[i]+H[i]);}}
 const T=K.map((k,j)=>[k,X[j],Y[j],W[j],H[j]]),cells=new Uint8Array(side*side);
 for(const [k,x,y,w,h] of T){if(x+w>side||y+h>side)throw Error("orientation bound");for(let a=y;a<y+h;a++)for(let b=x;b<x+w;b++)if(cells[a*side+b]++)throw Error("orientation overlap");}
 if(K.reduce((sum,k)=>sum+k*(k+1),0)===side*side&&cells.includes(0))throw Error("orientation gap");
 return {result:"witness",constraints:constraints.length,enumerated,nodes:count,tiles:T};
}
if(process.argv[1] && pathToFileURL(process.argv[1]).href === import.meta.url) {
 const spec = JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 if(spec.geometry){
   for(const [mask,coords] of Object.entries(spec.geometry)){
     const T=coords.slice().sort((a,b)=>a[0]-b[0]), K=T.map(t=>t[0]);
     const side=Math.round(Math.sqrt(K.reduce((sum,k)=>sum+k*(k+1),0)));
     const result=orientOrder(K,initialOrder(T,false),initialOrder(T,true),side);
     if(result.result!=="witness")throw Error("positive layout "+mask+" failed");
     console.log(JSON.stringify([mask,result.constraints,result.nodes]));
   }
 }else{
   console.log(JSON.stringify(orientOrder(spec.labels,spec.firstOrder,spec.secondOrder,spec.side,{cap:spec.nodeCap??30000})));
 }
}
