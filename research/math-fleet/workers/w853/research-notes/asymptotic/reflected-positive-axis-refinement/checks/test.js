'use strict';
const {oneOther}=require('./one-other');
function choose(n,k){let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-i+1)/BigInt(i);return r;}
function fact(n){let r=1n;for(let i=1;i<=n;i++)r*=BigInt(i);return r;}
function perm(a){const n=a.length,z=Array(1<<n).fill(0n);z[0]=1n;for(let mask=0;mask<(1<<n)-1;mask++){let i=0;for(let j=mask;j;j&=j-1)i++;for(let k=0;k<n;k++)if(!(mask>>k&1))z[mask|1<<k]+=z[mask]*a[i][k];}return z.at(-1);}
function test(){const W=10n**24n;let trials=0,bounds=0,nonzero=0;
 for(let n=5;n<=11;n++)for(let kind=1;kind<=3;kind++)for(const parity of [-1,1])for(const sign of [-1n,1n]){
 const N=BigInt(n),m=Math.floor(n/2),u=Array.from({length:m},(_,i)=>BigInt(1+(i*kind+i*i)%4)),v=[...u,...(n%2?[0n]:[]),...u.slice().reverse().map(x=>-x)],w=Array(n).fill(0n);
 if(parity===1){w[0]=w[n-1]=1n;w[1]=w[n-2]=-1n;}else {w[0]=u[1];w[1]=-u[0];w[n-1]=-u[1];w[n-2]=u[0];}
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n),sv=dot(v,v),sw=dot(w,w);if(dot(v,w)!==0n||w.reduce((s,x)=>s+x,0n)!==0n)throw Error('basis');
 const row=v.reduce((mx,a,i)=>{const q=25n*a*a*sw+9n*w[i]*w[i]*sv;return q>mx?q:mx;},0n),hi=oneOther(n,[1n,3n],[1n,3n],[1n,5n],[1n,5n],[1n,5n],[N*row,225n*sv*sw],W);
 const E=Array.from({length:n+1},()=>Array(n+1).fill(0n));E[0][0]=1n;
 for(let i=0;i<n;i++)for(let k=i+1;k>=1;k--)for(let j=0;j<=k;j++)E[k-j][j]+=(k===j?0n:v[i]*E[k-j-1][j])+(j===0?0n:w[i]*E[k-j][j-1]);
 let num=0n;const T=15n*sv*sw;for(let k=0;k<=n;k++)for(let j=0;j<=k;j++){
 let a=k-j,b=j,co=E[a][b];num+=(k%2?-1n:1n)*N**BigInt(k)*(5n*sw)**BigInt(a)*(3n*sign*sv)**BigInt(b)*co*co*fact(n-k)*fact(a)*fact(b)*T**BigInt(n-k);
 if(j===1&&k>=3&&((k%2===1&&sign===1n)||(k%2===0&&sign===-1n))){const z=W*N**BigInt(k)*co*co,den=BigInt(k)*choose(n,k)*(3n*sv)**BigInt(k-1)*5n*sw;if(hi[k]*den<z)throw Error('one-excitation upper');bounds++;if(co)nonzero++;}
 }
 const A=v.map((a,i)=>v.map((b,j)=>T-N*(5n*sw*a*b+3n*sign*sv*w[i]*w[j])));if(perm(A)!==num)throw Error('rank-two full normalized polynomial');trials++;
 }
 return {orders:[5,11],profiles:trials,adverseOneCoordinateChecks:bounds,nonzero:nonzero,entirePermanentIdentities:trials};
}
module.exports={test};if(require.main===module)console.log(JSON.stringify(test()));
