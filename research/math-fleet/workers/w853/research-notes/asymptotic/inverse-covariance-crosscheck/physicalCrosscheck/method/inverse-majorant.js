'use strict';
function inverseMajorant(sample,num=1,den=1){
 const n=sample.f.length,N=BigInt(n),Q=10n**12n,W=10n**12n,F=10n**14n,eps=20n;
 const floor=(x,y)=>x/y-(x%y<0n?1n:0n),ceil=(x,y)=>-floor(-x,y),abs=x=>x<0n?-x:x;
 const nu=BigInt(Math.max(0,...sample.axes.axes.flatMap(x=>x.brackets.map(v=>-v[0])))),a=ceil(nu*BigInt(num),BigInt(den));
 if(2n*a<=nu+eps||sample.z.centeredMatrixOperatorError!=='2e-11')throw Error('insufficient inverse margin');
 const c=sample.scale.map(BigInt),D=N**4n*Q*Q,T=c.map((x,i)=>c.map((y,j)=>x*y*BigInt(sample.f[Math.abs(i-j)]))),r=T.map(row=>row.reduce((s,v)=>s+v,0n)),total=r.reduce((s,v)=>s+v,0n);
 const B=T.map((row,i)=>row.map((v,j)=>-N*N*v+N*(r[i]+r[j])-total));
 const H=B.map((row,i)=>row.map((v,j)=>v+(i===j?2n*a*(D/Q):0n)));
 const aug=H.map((row,i)=>[...row.map(v=>Number(v)/Number(D)),...row.map((_,j)=>i===j?1:0)]);
 for(let k=0;k<n;k++){let ix=k;for(let j=k+1;j<n;j++)if(Math.abs(aug[j][k])>Math.abs(aug[ix][k]))ix=j;
 [aug[k],aug[ix]]=[aug[ix],aug[k]];const v=aug[k][k];if(!Number.isFinite(v)||v===0)throw Error('proposal');for(let j=0;j<2*n;j++)aug[k][j]/=v;
 for(let i=0;i<n;i++)if(i!==k){const u=aug[i][k];for(let j=0;j<2*n;j++)aug[i][j]-=u*aug[k][j];}}
 const Y=B.map((row,i)=>row.map((_v,j)=>{const l=Math.round((aug[i][n+j]+aug[j][n+i])/2*Number(W));if(!Number.isSafeInteger(l))throw Error('inverse proposal range');return BigInt(l);}));
 const G=D*W,rows=Array(n).fill(0n),cols=Array(n).fill(0n);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let v=i===j?G:0n;for(let k=0;k<n;k++)v-=H[i][k]*Y[k][j];rows[i]+=abs(v);cols[j]+=abs(v);}
 const residual=ceil(Q*[...rows,...cols].reduce((m,v)=>v>m?v:m,0n),G),gap=2n*a-nu-eps;
 const shift=eps+ceil(2n*a*a*eps,gap*(2n*a-nu))+ceil(2n*a*a*residual,gap*Q);
 const bot=D*Q*Q*W,T0=B.map((row,i)=>row.map((b,j)=>floor(F*(b*Q*Q*W+2n*a*a*Y[i][j]*D),bot)));
 const rr=T0.map(row=>row.reduce((v,x)=>v+x,0n)),sum=rr.reduce((s,v)=>s+v,0n),extra=N+shift*(F/Q);
 const A=T0.map((row,i)=>row.map((v,j)=>N*N*v-N*(rr[i]+rr[j])+sum+(i===j?N*N-N:-N)*extra));
 return {A,J:F*N*N,diagnostic:{nu:String(nu),a:String(a),residualTrillionths:String(residual),shiftTrillionths:String(shift)}};
}
module.exports={inverseMajorant};