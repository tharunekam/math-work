"use strict";
const U=1n<<70n;
function gcd(a,b){if(a<0n)a=-a;while(b){const r=a%b;a=b;b=r;}return a;}
function add(a,b){const u=gcd(a[1],b[1]),v=a[1]/u*b[1],s=a[0]*(b[1]/u)+b[0]*(a[1]/u),g=gcd(s,v);return [s/g,v/g];}
function logMantissa(n,d){const T=n-d,D=n+d,cl=(a,b)=>(a+b-1n)/b;let x=T*U/D,y=cl(T*U,D),x2=x*x/U,y2=cl(y*y,U),l=0n,h=0n;for(let i=1n;i<=81n;i+=2n){l+=x/i;h+=cl(y,i);x=x*x2/U;y=cl(y*y2,U);}return [2n*l,2n*h+1n];}
const ln2=logMantissa(2n,1n);
function logBounds(n,d=1n){if(n<=0n||d<=0n)throw Error("log domain");if(n<d){const b=logBounds(d,n);return[-b[1],-b[0]];}let k=BigInt(n.toString(2).length-d.toString(2).length);if(n<d<<k)k--;const z=logMantissa(n,d<<k);return[z[0]+k*ln2[0],z[1]+k*ln2[1]];}
function fact(n){let v=1n;for(let i=2;i<=n;i++)v*=BigInt(i);return v;}
function weights(f){const n=f.length,x=Array(n).fill(1);for(let k=0;k<85;k++){const b=x.map((u,i)=>Math.sqrt(u/f.reduce((v,_,j)=>v+f[Math.abs(i-j)]*x[j],0)));x.splice(0,n,...b);}return x.map(v=>BigInt(Math.max(1,Math.round(v*n*10000))));}
function tangent(f,P){
 const n=f.length,y=weights(f),k=Math.round(21*n/61),h=n>>1,groups=[k,h-k,n-h-k,k],g=groups.flatMap((m,i)=>Array(m).fill(i)),slots=groups.map((_,i)=>i).sort((i,j)=>groups[i]-groups[j]),last=slots.pop(),stride=[];let size=1;for(const i of slots){stride.push(size);size*=groups[i]+1;}
 const capacity=Array.from({length:size},(_,s)=>{const x=slots.map((g,i)=>Math.floor(s/stride[i])%(groups[g]+1));return [x.reduce((a,b)=>a+b,0),x.map((v,i)=>v<groups[slots[i]])];});
 const M=f.map((_,i)=>y.map((v,j)=>v*BigInt(f[Math.abs(i-j)]))),b=M.map(row=>{const a=[0n,0n,0n,0n];row.forEach((z,j)=>a[g[j]]+=z);return a;});
 let dp=Array(size).fill(0n);dp[0]=1n;const forward=[];for(let i=0;i<n;i++){forward.push(dp);const nx=Array(size).fill(0n);for(let s=0;s<size;s++){if(!dp[s])continue;const [pop,ok]=capacity[s];if(i-pop<groups[last])nx[s]+=dp[s]*b[i][last];for(let z=0;z<3;z++)if(ok[z])nx[s+stride[z]]+=dp[s]*b[i][slots[z]];}dp=nx;}
 const Z=dp[size-1];if(Z<=0n)throw Error("zero block");let adj=Array(size).fill(0n);adj[size-1]=1n;const F=[];
 for(let i=n-1;i>=0;i--){const nx=Array(size).fill(0n),A=Array(4).fill(0n),fw=forward[i];for(let s=0;s<size;s++){const [p,ok]=capacity[s],d=i-p;if(d<0||d>groups[last])continue;if(d<groups[last]){A[last]+=fw[s]*adj[s];nx[s]+=adj[s]*b[i][last];}for(let z=0;z<3;z++)if(ok[z]){const e=adj[s+stride[z]],a=slots[z];nx[s]+=e*b[i][a];A[a]+=e*fw[s];}}
 if(A.reduce((v,c,j)=>v+c*b[i][j],0n)!==Z)throw Error("row marginal");F[i]=A;adj=nx;}
 const e=y.map((_,j)=>Z-M.reduce((t,row,i)=>t+row[j]*F[i][g[j]],0n)),occ=Array.from({length:n},()=>[0n,1n]);let loss=[0n,1n];
 for(let s=0;s<4;s++){const J=y.flatMap((_,j)=>g[j]===s?[j]:[]);if(J.reduce((v,j)=>v+e[j],0n)!==0n)throw Error("column total");
 const ell=M.map((row,i)=>F[i][s]*J.reduce((v,j)=>v<row[j]?v:row[j],row[J[0]])),L=ell.reduce((a,b)=>a+b,0n);if(J.some(j=>e[j]<-L))return null;const d=L||1n,v=Array(n).fill(0n);
 for(let i=0;i<n;i++)for(const j of J)v[Math.abs(i-j)]+=M[i][j]*F[i][s]*d+ell[i]*e[j];
 for(let j=0;j<n;j++)occ[j]=add(occ[j],[v[j],Z*d]);if(L>0n)loss=add(loss,[J.reduce((v,j)=>v+e[j]**2n,0n),Z*L]);}
 if(loss[0]>=loss[1]||occ.some(v=>v[0]<0n))return null;
 const num=Z*(loss[1]-loss[0])*groups.reduce((s,k)=>s*fact(k),1n),den=BigInt(P)*loss[1]*groups.reduce((s,k)=>s*BigInt(k)**BigInt(k),1n)*y.reduce((s,j)=>s*j,1n),logs=[0n],slope=[0n];let a=logBounds(num,den)[0];
 for(let d=1;d<n;d++){const [r,u]=occ[d];slope.push(r*U/u);logs.push(logBounds(BigInt(d))[0]);a-=(r*logBounds(BigInt(f[d]))[1]+u-1n)/u;}
 let base=a*U;for(let d=1;d<n;d++)base+=slope[d]*logs[d];return {base,scale:U*U,slope,logs};
}
module.exports={tangent,logBounds};