'use strict';
const U=1000000n,C=10n**12n;
const floor=(x,y)=>x/y-(x%y<0n?1n:0n),ceil=(x,y)=>-floor(-x,y),abs=x=>x<0n?-x:x;
function capMoment(sample,L,vlow,vhigh,p,kind=p===3?"signed":"absolute",row=null) {
 const n=sample.f.length,N=BigInt(n),c=sample.scale.map(BigInt),a=c.map(x=>Number(x)/Number(C)),iMax=Math.floor(Math.sqrt(L));
 if(n!==49||!(p>=2&&p<=8)||vlow<=0||vhigh<vlow||sample.f.some((x,i)=>i!==x))throw Error('arguments');
 const s0=a.map((x,i)=>a.map((y,j)=>x*y*Math.abs(i-j)/(n*n)));
 const rhs=s0.map(row=>row.reduce((z,v)=>{const x=n*v-1,d=kind==='signed'?-p*x**(p-1):Math.sign(x)*p*Math.abs(x)**(p-1);return z-v*d;},0));
 const M=s0.map((r,i)=>[...r.map((x,j)=>x+(i===j?1:0)),rhs[i]]);
 for(let k=0;k<n;k++){let sel=k;for(let j=k+1;j<n;j++)if(Math.abs(M[j][k])>Math.abs(M[sel][k]))sel=j;[M[k],M[sel]]=[M[sel],M[k]];const t=M[k][k];for(let j=k;j<=n;j++)M[k][j]/=t;for(let i=0;i<n;i++)if(i!==k){const x=M[i][k];for(let j=k;j<=n;j++)M[i][j]-=x*M[k][j];}}
 const hRow=row===null?0n:BigInt(Math.round(rhs[row]*Number(U)));const y=M.map(r=>BigInt(Math.round(r[n]*Number(U))));
 const s=BigInt(p),den=N*C**3n*10n**6n,LO=BigInt(vlow)**2n*(C-20n)*U,HI=BigInt(vhigh)**2n*(C+20n)*U;
 const mixed=(t,d)=>(kind==='signed'?(U-t)**s:abs(U-t)**s)+d*(t-U)*U**(s-2n);
 function upper(l,h,d){const A=mixed(l,d),B=mixed(h,d);let mx=A>B?A:B;
 if(kind==="signed"&&p===3&&d>=0n){const b=d*U;let t=BigInt(Math.floor(Math.sqrt(Number(b)/3)));while(3n*t*t>b)t--;while(3n*(t+1n)**2n<=b)t++;const z=U+t;
 if(z>=l&&z<h){const e=mixed(z,d)+abs(d*U-3n*t*t);if(e>mx)mx=e;}}
 if(kind==="lower"&&p===2){let z=U-floor(d,2n);if(z<l)z=l;if(z>h)z=h;let v=mixed(z,d);v-=1n;const least=[v,A,B].reduce((a,b)=>a<b?a:b);return -least;}return mx;}
 const t=Array.from({length:n},()=>Array(n).fill(null));for(let d=1;d<n;d++)for(let j=Math.max(1,d-iMax);j<=Math.min(n-1,d+iMax);j++){
 let z=0n;if(row===null){for(let i=0;i+d<n;i++){const v=c[i]*c[i+d]*BigInt(j);z+=2n*upper(floor(v*LO,den),ceil(v*HI,den),y[i]+y[i+d]);}}else{for(const j2 of [row-d,row+d])if(j2>=0&&j2<n){const v=c[row]*c[j2]*BigInt(j);z+=upper(floor(v*LO,den),ceil(v*HI,den),hRow);}}t[d][j]=z;}
 const col=Array(n).fill(0n);
 for(let i=2;i<n;i++){col[i]=col[i-1]+floor(t[i][i]-t[i][i-1]+t[i-1][i]-t[i-1][i-1],2n);}
 let dp=Array(L+1).fill(null);dp[0]=0n;
 for(let d=1;d<n;d++){const next=Array(L+1).fill(null);for(let j=Math.max(1,d-iMax);j<=Math.min(n-1,d+iMax);j++){const e=(j-d)**2,g=t[d][j]+col[d]-col[j];for(let h=e;h<=L;h++)if(dp[h-e]!==null){const a=dp[h-e]+g;if(next[h]===null||a>next[h])next[h]=a;}}dp=next;}
 const sg=kind==='lower'?-1n:1n,diag=row===null?y.reduce((v,w)=>v+sg*mixed(0n,2n*w),0n):sg*mixed(0n,hRow),num=dp[L]+diag;
 return {n,L,p,kind,vlow,vhigh,unitsMillionths:Number(sg*ceil(num*U,(row===null?N*N:N)*U**s))};}
module.exports={capMoment};