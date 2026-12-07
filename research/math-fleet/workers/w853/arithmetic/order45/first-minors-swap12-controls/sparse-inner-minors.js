"use strict";

// Rank-two path-distance sweep with signed corrections on finitely many near
// diagonals. One absent row and one absent column give a first minor.
function minorWithOmissions(n,inner,missingRows=[],missingCols=[]){
 if(!Number.isInteger(n)||n<2||n>100||inner.length>7||inner[0]!==0)throw Error("matrix parameters");
 const rows=new Set(missingRows),cols=new Set(missingCols);
 if(rows.size!==cols.size||rows.size!==missingRows.length||cols.size!==missingCols.length||
    [...rows,...cols].some(x=>!Number.isInteger(x)||x<0||x>=n))throw Error("invalid omitted endpoints");
 const before=(s,i)=>{let count=0;for(const v of s)if(v<i)count++;return count;};
 const special=[];for(let d=1;d<inner.length;d++)if(inner[d]!==d)special.push([d,BigInt(inner[d]-d)]);
 const radius=special.length?Math.max(...special.map(v=>v[0])):0;
 const masks=2**(radius+1),stride=n+2,block=stride**3,square=stride*stride;
 if(masks*masks*block>=2**52)throw Error("packing range");
 const pop=Array(masks).fill(0);for(let x=1;x<masks;x++)pop[x]=1+pop[x&(x-1)];
 const small=Array.from({length:(n+2)**2},(_,i)=>BigInt(i));
 function put(map,k,v){if(v!==0n)map.set(k,(map.get(k)||0n)+v);}
 let start=new Map([[0,1n]]);
 for(let i=0;i<n;i++){
  const mid=new Map(),end=new Map(),hasRow=!rows.has(i),hasCol=!cols.has(i);
  const bal=before(rows,i)-before(cols,i);
  const nextBal=bal+Number(hasCol)-Number(hasRow);
  const rowsLeft=n-1-i-(rows.size-before(rows,i+1)),colsLeft=n-1-i-(cols.size-before(cols,i+1));
  for(const [key,value] of start){
   if(!value)continue;
   const z=Math.floor(key/block),R=Math.floor(z/masks),C=z%masks;
   const base=key-z*block,k=Math.floor(base/square),r=Math.floor(base/stride)%stride,c=base%stride;
   const l=k+pop[C]-pop[R]+bal;
   if(!hasRow){if(!(R&1))put(mid,key,value);continue;}
   if(R&1){put(mid,key-masks*block,value);continue;}
   put(mid,key+square,-small[i]*value);put(mid,key+square+stride,value);
   if(l>c)put(mid,key,small[l-c]*value);
   if(c)put(mid,key-1,small[c*i]*value);
   for(const [d,v] of special)if(i+d<n&&!cols.has(i+d)&&!(C&(1<<d)))put(mid,key+(1<<d)*block,v*value);
  }
  for(const [key,value] of mid){
   if(!value)continue;
   const z=Math.floor(key/block),R=Math.floor(z/masks),C=z%masks;
   const base=key-z*block,k=Math.floor(base/square),r=Math.floor(base/stride)%stride,c=base%stride;
   function emit(mr,mc,kk,rr,cc,v){
    const NR=mr>>>1,NC=mc>>>1,ll=kk+pop[NC]-pop[NR]+nextBal;
    if(kk<rr||ll<cc||kk+pop[NC]>colsLeft||ll+pop[NR]>rowsLeft)return;
    put(end,(NR*masks+NC)*block+(kk*stride+rr)*stride+cc,v);
   }
   if(!hasCol){if(!(C&1))emit(R,C,k,r,c,value);continue;}
   if(C&1){emit(R,C^1,k,r,c,value);continue;}
   emit(R,C,k,r,c,-small[i]*value);emit(R,C,k,r,c+1,value);
   if(k>r)emit(R,C,k-1,r,c,small[k-r]*value);
   if(r)emit(R,C,k-1,r-1,c,small[r*i]*value);
   for(const [d,v] of special)if(i+d<n&&!rows.has(i+d)&&!(R&(1<<d)))emit(R|(1<<d),C,k,r,c,v*value);
  }
  start=end;
 }
 return start.get(0)||0n;
}
function minor(n,inner,missingRow=-1,missingCol=-1){
 if((missingRow===-1)!==(missingCol===-1))throw Error("missing endpoints");
 return minorWithOmissions(n,inner,missingRow===-1?[]:[missingRow],missingCol===-1?[]:[missingCol]);
}
function tailCertificate(n,inner,start){
 if(!Number.isInteger(start)||start<inner.length||start>=n)throw Error("tail begins outside fixed profile");
 if(inner.slice().sort((a,b)=>a-b).some((v,i)=>v!==i))throw Error("inner labels");
 const base=minor(n,inner),weights=[];
 for(let d=start;d<n;d++){
  let sum=0n;
  // Simultaneous reversal and transposition identify the two endpoint minors.
  for(let i=0;i<Math.ceil((n-d)/2);i++)sum+=BigInt(2*i===n-d-1?1:2)*minor(n,inner,i,i+d);
  weights.push(2n*BigInt(d)*sum);
 }
 return {n,inner,start,base:String(base),weights:weights.map(String),
  decreasing:weights.every((v,i)=>i===0||weights[i-1]>=v)};
}
module.exports={minor,minorWithOmissions,tailCertificate};
