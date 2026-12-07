"use strict";
function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a;}
function add(a,b){let g=gcd(a[1],b[1]),t=a[0]*(b[1]/g)+b[0]*(a[1]/g),d=(a[1]/g)*b[1],h=gcd(t,d);return[t/h,d/h];}
function factorial(k){let t=1n;for(let i=2;i<=k;i++)t*=BigInt(i);return t;}
function columnWeights(f){const n=f.length,x=Array(n).fill(1);for(let iter=0;iter<85;iter++){
 const next=[];for(let i=0;i<n;i++){let s=0;for(let j=0;j<n;j++)s+=f[Math.abs(i-j)]*x[j];next.push(Math.sqrt(x[i]/s));}x.splice(0,n,...next);
 }return x.map(v=>Math.max(1,Math.round(v*n*10000)));}
function blockData(f,column,groups,natural,tangent=false){
 const n=f.length,k=groups.slice(),G=k.length;
 if((tangent ? !f.slice(1).every(x=>Number.isSafeInteger(x)&&x>0) : [...f].sort((a,b)=>a-b).some((x,i)=>x!==i))||f[0]!==0||column.length!==n||!column.every(w=>Number.isSafeInteger(w)&&w>0)||k.some(d=>!Number.isInteger(d)||d<=0)||k.reduce((a,b)=>a+b,0)!==n)throw Error("inputs");
 const cs=k.flatMap((v,g)=>Array(v).fill(g)),inds=k.map((_,i)=>i).sort((a,b)=>k[a]-k[b]),last=inds.pop(),stride=[],shape=inds.map(g=>k[g]+1);
 let size=1;for(let a of shape){stride.push(size);size*=a;}
 const used=new Int16Array(size),can=inds.map(()=>new Uint8Array(size));
 for(let s=0;s<size;s++)for(let t=0;t<inds.length;t++){let dig=Math.floor(s/stride[t])%shape[t];used[s]+=dig;can[t][s]=Number(dig<k[inds[t]]);}
 const M=f.map((_,i)=>column.map((w,j)=>BigInt(f[Math.abs(i-j)])*BigInt(w)));
 const b=M.map(row=>{const v=Array(G).fill(0n);for(let j=0;j<n;j++)v[cs[j]]+=row[j];return v;});
 const forward=[],F=Array(n);let dp=Array(size).fill(0n);dp[0]=1n;
 for(let i=0;i<n;i++){forward.push(dp);let next=Array(size).fill(0n);
 for(let s=0;s<size;s++){if(dp[s]===0n)continue;if(i-used[s]<k[last])next[s]+=dp[s]*b[i][last];for(let h=0;h<inds.length;h++)if(can[h][s])next[s+stride[h]]+=dp[s]*b[i][inds[h]];}dp=next;}
 const Z=dp[size-1];if(!Z)throw Error("zero block coefficient");
 let adj=Array(size).fill(0n);adj[size-1]=1n;
 for(let i=n-1;i>=0;i--){let next=Array(size).fill(0n),d=Array(G).fill(0n),fw=forward[i];for(let s=0;s<size;s++){let l=i-used[s];if(l<0||l>k[last])continue;
 if(l<k[last]){d[last]+=fw[s]*adj[s];next[s]+=b[i][last]*adj[s];}
 for(let h=0;h<inds.length;h++)if(can[h][s]){let g=inds[h],z=adj[s+stride[h]];d[g]+=fw[s]*z;next[s]+=b[i][g]*z;}}
 if(d.reduce((t,v,g)=>t+v*b[i][g],0n)!==Z)throw Error("row marginal");
 F[i]=d;adj=next;}
 const e=column.map((_,j)=>Z-M.reduce((s,row,i)=>s+row[j]*F[i][cs[j]],0n));
 let loss=[0n,1n];
 const contributions=Array.from({length:n},()=>[0n,1n]), grouped=[];
 for(let g=0;g<G;g++){
  let J=f.flatMap((_,j)=>cs[j]===g?[j]:[]);if(J.reduce((s,j)=>s+e[j],0n)!==0n)throw Error("block marginal");
  const L=F.reduce((s,d,i)=>s+d[g]*J.reduce((v,j)=>v<M[i][j]?v:M[i][j],M[i][J[0]]),0n);
  if(!L&&J.some(j=>e[j]!==0n))return {status:"no feasible repair"};
  if(tangent){
   const sums=Array(n).fill(0n),den=L||1n;
   for(let i=0;i<n;i++){
    const low=F[i][g]*J.reduce((v,j)=>v<M[i][j]?v:M[i][j],M[i][J[0]]);
    for(const j of J)sums[Math.abs(i-j)]+=M[i][j]*F[i][g]*den+low*e[j];
   }
   grouped.push({sums,den});
  }
  if(!L)continue;
  if(J.some(j=>e[j]<-L))return {status:"repair sign"};
  loss=add(loss,[J.reduce((s,j)=>s+e[j]**2n,0n),Z*L]);
 }
 if(tangent){
  const product=grouped.reduce((p,g)=>p*g.den,1n),totalDen=Z*product,nums=Array(n).fill(0n);
  for(const {sums,den} of grouped){const mult=product/den;for(let d=0;d<n;d++)nums[d]+=sums[d]*mult;}
  if(loss[0]>=loss[1]||nums.some(v=>v<0n))return {status:"outside comparison"};
  if(nums.reduce((a,b)=>a+b)!==BigInt(n)*totalDen||nums[0]!==0n)throw Error("tangent mass");
  for(let d=0;d<n;d++){contributions[d]=[nums[d],totalDen];}
  const numerator=Z*(loss[1]-loss[0])*k.reduce((t,m)=>t*factorial(m),1n);
  const denominator=BigInt(natural)*column.reduce((t,v)=>t*BigInt(v),1n)*k.reduce((t,m)=>t*BigInt(m)**BigInt(m),1n)*loss[1];
  return {status:"bound",base:[numerator,denominator],contributions};
 }
 const Delta=f.reduce((d,v,i)=>d+BigInt((v-i)**2),0n),scale=256n*BigInt(n)**2n;
 let nn=Z*(loss[1]-loss[0])*(scale-Delta)*k.reduce((t,m)=>t*factorial(m),1n);
 let dd=BigInt(natural)*column.reduce((t,v)=>t*BigInt(v),1n)*k.reduce((t,m)=>t*BigInt(m)**BigInt(m),1n)*loss[1]*scale;
 if(scale<=Delta||loss[0]>=loss[1])return {status:"outside comparison"};
 return {status:nn>dd?"strict":"inconclusive",lowerBillionths:String(nn*1000000000n/dd),repairUpperBillionths:String((loss[0]*1000000000n+loss[1]-1n)/loss[1]),squaredDisplacement:String(Delta)};
}
function certify(f,column,groups,natural){return blockData(f,column,groups,natural);}
function tangent(f,column,groups,natural){return blockData(f,column,groups,natural,true);}
module.exports={certify,columnWeights,tangent};