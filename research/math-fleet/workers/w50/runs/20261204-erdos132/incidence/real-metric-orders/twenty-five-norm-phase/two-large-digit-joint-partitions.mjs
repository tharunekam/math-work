import {pathToFileURL} from "node:url";
import {binary,three,four,five,pentagonCenter} from "./classified-inner-spectra.mjs";
const G=[1,3,5,7,9,12,13,16,19],minH=m=>G.findIndex(x=>x>=m);
function localShapes(m,matching,full){
 const rows=[];let w=[];
 function finish(){const s=w.length,M=w.at(-1);if(s<2||s>15||M===1)return;
  for(let k=minH(M);k<=8-minH(s);k++){const c=8-k;if(!c||c===1&&M>2*k+1)continue;
   const lo=w.map(x=>Math.max(0,x-G[k-1])),hi=w.map(x=>Math.floor(x/2));
   if(k===1){if(M>2)continue;}
   if(k===2){if(M>4)continue;if(full)for(let i=0;i<s;i++)if(w[i]===4)lo[i]=hi[i]=1;}
   const alloc=[];let possible=[];
   function choose(i,n){
    if(i===s){if(n<matching||full&&n!==matching)return;
     const marked=alloc.filter(x=>x>0).length;
     if((marked>=8&&c<11)||(marked>=6&&c<8)||(marked>=5&&c<4)||(marked>=4&&c<4)||(marked>=3&&c<3)||(marked>=2&&c<2))return;
     possible.push([...alloc]);return;}
    for(let d=lo[i];d<=hi[i];d++){if(full&&n+d>matching)break;if(i&&w[i]===w[i-1]&&d<alloc.at(-1))continue;alloc.push(d);choose(i+1,n+d);alloc.pop();}
   }choose(0,0);
   if(possible.length)rows.push({w:[...w],k,c,alloc:possible});
  }
 }
 function part(n,a){if(!n){finish();return;}for(let x=a;x<=n;x++){w.push(x);part(n-x,x);w.pop();}}part(m,1);return rows;
}

function aggregate(k,w,quota,diameterCap,ordinaryCap){function fixedPool(k,M){
 if(k===2&&(M===4||M===5))return binary.map(x=>x[1]);
 if(k===3&&M===6)return[three,pentagonCenter];
 if(k===3&&M===7)return[three];
 if(k===4&&(M===8||M===9))return[four];
 if(k===5&&(M===11||M===12))return[five];
 return [];
}
function canPay(k,w,pool){
 if(!pool.length)return true;
 const order=w.filter(m=>m>1).reverse();
 for(const rows of pool){
  const upper=Array.from({length:order.length+1},()=>Array(k).fill(0));
  for(let i=order.length-1;i>=0;i--)for(let j=0;j<k;j++)upper[i][j]=upper[i+1][j]+Math.max(...rows[order[i]].map(r=>r[j]));
  function visit(i,sums,seenD,seenOdd){
   if(sums[k-1]>diameterCap||sums.slice(0,-1).some((v,j)=>v>ordinaryCap||v+upper[i][j]<quota))return false;
   if(i===order.length)return true;
   for(const row of rows[order[i]]){
    if((row[k-1]&&seenOdd)||(row[k]&&seenD))continue;
    if(visit(i+1,sums.map((v,j)=>v+row[j]),seenD||Boolean(row[k-1]),seenOdd||Boolean(row[k])))return true;
   }return false;
  }if(visit(0,Array(k).fill(0),false,false))return true;
 }return false;
}
;return canPay(k,w,fixedPool(k,w.at(-1)));}
const unit=[0,0,1,3,5,7,9,12,14,18,20,23,27,30,33,37,41,43,46,50];
export {localShapes,aggregate,unit};
if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href)for(const [B,A,da,db,max,full]of [[18,15,2,5,7,true],[19,14,1,6,11,false]]){
 const b=localShapes(B,db,full),a=localShapes(A,da,full);a.push({w:[A],k:7,c:1,alloc:[[da]]});
 const received=[],total=[2,A,B].reduce((z,m)=>z+m*(m-1)/2,0);let scalar=0;
 for(const z of b)for(const y of a)if(z.k===y.k)for(let two=0;two<=1;two++){
  const rows=[...y.w,...z.w,...(two?[2]:[])].sort((a,b)=>a-b),E=rows.reduce((s,m)=>s+m*(m-1)/2,0),k=z.k,c=z.c,dmin=da+db,slack=total-7*36-dmin;
  if(E<36*(k-1)+dmin||E>36*(k-1)+max+slack||total-E<36*c||total-E>36*c+slack)continue;
  if(k>=2&&rows.reduce((s,m)=>s+unit[m],0)<36)continue;
  if(k>=2&&rows.reduce((s,m)=>s+Math.min(unit[m],Math.floor(3*m/2)),0)<36)continue;
  scalar++;if(!aggregate(k,rows,36,Math.min(max,E-(k-1)*36),36+slack))continue;
  received.push({B:z.w,A:y.w,pairInside:two,k,c,E});
 }
 console.log(JSON.stringify({B,A,scalar,received},null,2));}
