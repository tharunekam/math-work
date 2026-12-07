'use strict';
function bounded(K,H=100,first=0,last=null) {
 const patterns=[],allowed=new Set();
 const lcm=(a,b)=>{let i=a,j=b;while(j)[i,j]=[j,i%j];return a/i*b;};
 let L=1;for(let d=1;d<=K;d++)L=lcm(L,d);
 for(let d=1;d<=K;d++)for(let code=0;code<2**(d-1);code++){
   const pat=[1,...Array.from({length:d-1},(_,j)=>(code>>j&1)?-1:1)];
   const key=Array.from({length:L},(_,j)=>pat[j%d]).join(',');
   if(!allowed.has(key)){allowed.add(key);patterns.push(pat);}
 }
 const M=patterns.length;if(M>30)throw Error('unsigned catalogue mask');last=last??M;
 const all=2**M-1, plus=Array.from({length:H+1},(_,t)=>patterns.reduce((v,p,i)=>v+(p[t%p.length]===1?2**i:0),0));
 const pc=x=>{let n=0;while(x){x&=x-1;++n;}return n;};
 const rows=Array.from({length:10},()=>{const a=new Int8Array(H+1);a[0]=1;return a;});
 const host=rows[1],g=Array.from({length:10},()=>new Int32Array(H+1));for(let w=1;w<=9;w++)g[w][0]=1;
 const at=Array.from({length:H+1},(_,n)=>Array.from({length:8},(_,i)=>i+2).filter(w=>n%w===0));
 const mask=Array(10).fill(all),counts=Array(H+1).fill(0);let high=0,best=null;
 const u=new Float64Array(H+1);u[0]=1;for(let w=2;w<=9;w++)for(let t=w;t<=H;t++)u[t]+=u[t-w];
 if(u.reduce((a,b)=>a+b,0)>=0x7fffffff)throw Error('coefficient bound');
 function recur(n,j,mul) {
   if(n>H)return;
   if(j<at[n].length){
     const w=at[n][j],t=n/w,old=mask[w],a=old&plus[t],b=old&~plus[t];
     if(a){mask[w]=a;rows[w][t]=1;recur(n,j+1,a===old?mul:mul/pc(old)*pc(a));}
     if(b){mask[w]=b;rows[w][t]=-1;recur(n,j+1,b===old?mul:mul/pc(old)*pc(b));}
     mask[w]=old;return;
   }
   for(let w=2;w<=9;w++){
     let v=0;for(let t=n,k=0;t>=0;t-=w,++k)v+=rows[w][k]*g[w-1][t];g[w][n]=v;
   }
   let z=0;for(let i=0;i<n;i++)z+=host[i]*g[9][n-i];
   for(const sign of [-1,1])if(Math.abs(z+sign)<=1){
     host[n]=sign;counts[n]+=mul;if(!Number.isSafeInteger(counts[n]))throw Error('count overflow');
     if(n>high){high=n;best={host:Array.from(host.slice(0,n+1),s=>s===1?'+':'-').join(''),higher:mask.slice(2).map(x=>patterns[Math.log2(x&-x)])};}
     recur(n+1,0,mul);
   }
 }
 for(let k=first;k<last;k++){mask[2]=2**k;counts[0]+=M**7;recur(1,0,M**7);}
 const sums=counts.slice(0,high+2);return {K,H,first,last,patterns,configs:counts[0],high,weightedSuccessfulPrefixes:sums,visits:sums.slice(1).reduce((a,b)=>a+b,0),best};
}
module.exports={bounded};if(require.main===module)console.log(JSON.stringify(bounded(...process.argv.slice(2).map(Number)),null,2));
