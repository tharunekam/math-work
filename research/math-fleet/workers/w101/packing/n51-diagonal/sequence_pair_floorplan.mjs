import fs from "node:fs";
import {pathToFileURL} from "node:url";

// Input rectangles already have pairwise disjoint interiors. The area captured
// by a square window is therefore the sum of the per-rectangle intersections.
export function bestCornerWindow(side, right, top, width, height, extentX, extentY) {
  let best = {missing: Infinity, x: 0, y: 0};
  const farX = Math.max(0, extentX - side), farY = Math.max(0, extentY - side);
  for (const x of (farX ? [0, farX] : [0])) {
    for (const y of (farY ? [0, farY] : [0])) {
      let outside = 0;
      for (let j = 0; j < right.length; j++) {
        const w = Math.max(0, Math.min(right[j], x + side) - Math.max(right[j] - width[j], x));
        const h = Math.max(0, Math.min(top[j], y + side) - Math.max(top[j] - height[j], y));
        outside += width[j] * height[j] - w * h;
      }
      if (outside < best.missing) best = {missing: outside, x, y};
    }
  }
  return best;
}

export function sequenceFloorplan(S,K,initial,opt){
 const n=K.length,T=Array.from(initial).sort((a,b)=>a[0]-b[0]);
 const tileKind=opt.tileKind??"oblong";
 if(!["oblong","domino"].includes(tileKind))throw Error("unknown rectangle family");
 const long=K.map(k=>tileKind==="domino"?2*k:k+1);
 if(T.length!==n||T.some((t,i)=>t[0]!==K[i]))throw Error("input labels");
 const X=Float64Array.from(T,t=>t[1]+t[3]/2),Y=Float64Array.from(T,t=>t[2]+t[4]/2),rli=Array.from({length:n},(_,i)=>i);
 let R=opt.seed>>>0;const ran=()=>{R^=R<<13;R^=R>>>17;R^=R<<5;return (R>>>0)/4294967296},ix=(m)=>Math.floor(ran()*m);
 const dx=new Int16Array(n),dy=new Int16Array(n),rp=new Int16Array(n),H=new Int16Array(n),W=new Int16Array(n),Z=new Float64Array(2),A=new Int16Array(n),B=new Int16Array(n),F=new Int8Array(n);
 let minW=0,minH=0,best=Infinity,bestBox=null,peak=Infinity,bestA,bestB,bestF,bestLayout=null,validSafe=null,recordCount=0;
 // Both orders define two acyclic precedence graphs. Dynamic programming constructs the minimum horizontal and vertical coordinate for each rectangle.
 function place(){
  for(let v=0;v<n;v++){let j=B[v];rp[j]=v;W[j]=F[j]?long[j]:K[j];H[j]=F[j]?K[j]:long[j];}
  let xm=0,ym=0;
  for(let v=0;v<n;v++){const j=A[v],r=rp[j];let x=0,y=0;
   for(let u=0;u<v;u++){const i=A[u];if(rp[i]<r){if(dx[i]>x)x=dx[i];}else if(dy[i]>y)y=dy[i];}
   dx[j]=x+W[j];dy[j]=y+H[j];if(dx[j]>xm)xm=dx[j];if(dy[j]>ym)ym=dy[j];}
  minW=xm;minH=ym;
  const excess=Math.max(xm-S,0)+Math.max(ym-S,0);
  if (opt.scoreByCoverage) {
    const window = bestCornerWindow(S, dx, dy, W, H, xm, ym);
    // Keep the number of missing cells primary and use the extent to resolve ties.
    return window.missing / 20 + 0.001 * excess;
  }
  return excess+0.18*Math.max(xm-S,ym-S)+0.022*(xm+ym-2*S);
 }
 function memory(value){if(value>=best)return;
  best=value;recordCount++;bestBox=[minW,minH];bestA=Array.from(A);bestB=Array.from(B);bestF=Array.from(F);
  bestLayout=K.map((k,j)=>[k,dx[j]-W[j],dy[j]-H[j],W[j],H[j]]);
  const bound=Math.max(minW,minH);peak=Math.min(peak,bound);
 }
 function weightedOrder(reverse){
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
 function flip(a,b,t){let k=t[a];t[a]=t[b];t[b]=k;}
 function insert(a,b,t){const k=t[a];if(a<b){for(let p=a;p<b;p++)t[p]=t[p+1];}else for(let p=a;p>b;p--)t[p]=t[p-1];t[b]=k;}
 function swapLabels(i,j,t){for(let u=0;u<n;u++){if(t[u]===i)t[u]=j;else if(t[u]===j)t[u]=i;}}
 const seedOrders=opt.initialOrders;
 if (seedOrders && (seedOrders.length!==2 || seedOrders.some(p => p.length!==n ||
     new Set(p).size!==n || p.some(j=>!Number.isInteger(j)||j<0||j>=n)))) {
   throw Error("invalid initial floorplan orders");
 }
 let p0=seedOrders?.[0]??weightedOrder(false),q0=seedOrders?.[1]??weightedOrder(true);
 let f0=T.map((t,j)=>Number(t[3]===long[j]));
 function criticalMove() {
   // Record an actual longest chain of the current placement. Coordinate
   // arrays may describe a rejected proposal, so reconstruct them first.
   place();
   const horizontal=minW===minH?ran()<.5:minW>minH, end=horizontal?dx:dy;
   const span=horizontal?W:H;
   let current=0;
   for(let j=1;j<n;j++)if(end[j]>end[current])current=j;
   const chain=[current];
   for(let v=Array.prototype.indexOf.call(A,current)-1;v>=0;v--){
     const j=A[v];
     if((horizontal?rp[j]<rp[current]:rp[j]>rp[current]) && end[j]===end[current]-span[current]){
       current=j; chain.push(j);
     }
   }
   const reversibles=chain.filter(j=>horizontal?F[j]===1:F[j]===0);
   if(reversibles.length && (chain.length<2 || ran()<.30)){
     F[reversibles[ix(reversibles.length)]]^=1;
     return;
   }
   if(chain.length<2){ F[chain[0]]^=1; return; }
   const edge=ix(chain.length-1), u=chain[edge],v=chain[edge+1],t=ran()<.5?A:B;
   const from=Array.prototype.indexOf.call(t,u),to=Array.prototype.indexOf.call(t,v);
   if(ran()<.43)flip(from,to,t);
   else if(ran()<.5)insert(from,to,t);else insert(to,from,t);
 }
 for(let stage=0;stage<opt.restarts;stage++){
  const use=stage>0&&ran()<.78;
  A.set(use?bestA:p0);B.set(use?bestB:q0);F.set(use?bestF:f0);
  if(stage>0){for(let m=0;m<1+ix(6);m++){if(ran()<.5)F[ix(n)]^=1;else {const j=ix(n-1);flip(j,j+1,ran()<.5?A:B);}}}
  let val=place();memory(val);
  const uA=new Int16Array(n),uB=new Int16Array(n),uF=new Int8Array(n);
  let temp=opt.temperature*(stage%5===0?1.4:1),factor=Math.pow(.025/temp,1/opt.steps);
  for(let k=0;k<opt.steps;k++,temp*=factor){
   uA.set(A);uB.set(B);uF.set(F);
   const r=ran();let a=ix(n),b=Math.min(n-1,Math.max(0,a+(ran()<.5?-1:1)*(1+ix(ran()<.62?2:Math.min(12,n))))),t=ran()<.5?A:B;
   if(a===b)b=(a+1)%n;
   if(opt.chainMoves && ran()<opt.chainMoves){criticalMove();}else if(r<.25){F[a]^=1;}else if(r<.51){flip(a,b,t);}else if(r<.74){insert(a,b,t);}else if(r<.90){let i=ix(n),j=ix(n);if(ran()<.68)j=Math.min(n-1,Math.max(0,i+(ran()<.5?-1:1)*(1+ix(3))));swapLabels(i,j,A);swapLabels(i,j,B);}else{if(a>b)[a,b]=[b,a];for(let i=a,j=b;i<j;i++,j--)flip(i,j,t);}
   const z=place();if(z<best){memory(z);if(minW<=S&&minH<=S)break;}
   if(z<=val||ran()<Math.exp((val-z)/temp))val=z;else{A.set(uA);B.set(uB);F.set(uF);}
  }
  if(bestBox[0]<=S&&bestBox[1]<=S)break;
 }
 const [xmax,ymax]=bestBox,cells=new Uint8Array(xmax*ymax);let s=0;
 for(const [k,x,y,w,h] of bestLayout){if(x<0||y<0||x+w>xmax||y+h>ymax||Math.min(w,h)!==k||Math.max(w,h)!==(tileKind==="domino"?2*k:k+1))throw Error("corners");for(let v=y;v<y+h;v++)for(let u=x;u<x+w;u++){if(cells[v*xmax+u]++)throw Error("intersection");s++;}}
 if(s!==S*S)throw Error("area");
 return {bestBox,bestLayout,best,recordCount,bestA,bestB,bestF,full:xmax<=S&&ymax<=S};
}

if (process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
 const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
 console.log(JSON.stringify(sequenceFloorplan(input.side,input.labels,input.initial,input.options)));
}
