'use strict';
function distribution(payoffs,denominator=1000){
 const rows=payoffs.length,cols=payoffs[0].length;let lo=Infinity,hi=-Infinity;for(const w of payoffs){if(w.length!==cols)throw Error('payoff dimension');for(const x of w){if(!Number.isSafeInteger(x))throw Error('payoff integer');lo=Math.min(lo,x);hi=Math.max(hi,x);}}
 const scale=Math.max(1,hi-lo),width=rows+cols+1,end=width-1,a=Array.from({length:cols+1},()=>new Float64Array(width));for(let i=0;i<cols;i++){for(let j=0;j<rows;j++)a[i][j]=1+(payoffs[j][i]-lo)/scale;a[i][rows+i]=1;a[i][end]=1;}for(let j=0;j<rows;j++)a[cols][j]=-1;
 for(let iter=0;;iter++){if(iter>2000)throw Error('floating search cap');let enter=-1;for(let j=0;j<end;j++)if(a[cols][j]<-1e-10&&(enter<0||a[cols][j]<a[cols][enter]-1e-11))enter=j;if(enter===-1)break;
  let leave=-1,ratio=Infinity;for(let i=0;i<cols;i++)if(a[i][enter]>1e-10){const r=a[i][end]/a[i][enter];if(r<ratio-1e-12){ratio=r;leave=i;}}if(leave<0)throw Error('floating search unbounded');const row=a[leave],p=row[enter];for(let j=0;j<width;j++)row[j]/=p;
  for(let i=0;i<=cols;i++)if(i!==leave){const v=a[i][enter];if(Math.abs(v)>1e-15)for(let j=0;j<width;j++)a[i][j]-=v*row[j];}}
 const x=Array.from({length:cols},(_,i)=>Math.max(0,a[cols][rows+i])),sum=x.reduce((a,b)=>a+b,0);if(!(sum>0))throw Error('empty distribution');
 const real=x.map(v=>v*denominator/sum),cost=real.map(Math.floor),remain=denominator-cost.reduce((a,b)=>a+b,0),ix=x.map((_,i)=>i).sort((i,j)=>(real[j]-cost[j])-(real[i]-cost[i])||i-j);for(let i=0;i<remain;i++)cost[ix[i]]++;return cost;
}
function priceWord(n,f,p){return f.reduce((s,j,i)=>s+(i===j?0:p.cost[i][j]),p.base);}
function search(op,n,L,planes,prefix=[],iterations=15){const seen=new Set(),payoffs=[],records=[];let weights=planes.map((_,i)=>+(i===0));for(let it=0;it<iterations;it++){
  const ix=weights.map((w,i)=>w?i:-1).filter(i=>i>=0),r=op.minimizes(n,L,ix.map(i=>planes[i]),ix.map(i=>weights[i]),prefix,L);records.push({ix,weights:ix.map(i=>weights[i]),minimum:r.minima[L],ceil:r.ceiling,witness:r.witness});if(r.witness===null||r.strict[L])return {closed:true,records};
  const key=r.witness.join(',');if(seen.has(key))break;seen.add(key);const pay=planes.map(p=>priceWord(n,r.witness,p));payoffs.push(pay);if(pay.every(x=>256n*BigInt(n*n)*BigInt(x)<=BigInt(L)*1000000000n))break;weights=distribution(payoffs);
 }return {closed:false,records};}
module.exports={distribution,search,priceWord};
