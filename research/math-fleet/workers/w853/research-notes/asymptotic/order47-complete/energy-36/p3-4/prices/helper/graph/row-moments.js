'use strict';
function rowMoments(n,L,c,graph,lo,hi,D,row) {
 const U=1000000n,R=100000000n,C=1000000000000n,N=BigInt(n),DU=1000000000n,small=BigInt(Math.round(lo*1000)),large=BigInt(Math.round(hi*1000)),d=BigInt(D);
 const abs=x=>x<0n?-x:x,max=(a,b)=>a>b?a:b,fl=(x,y)=>x<0n?-((-x+y-1n)/y):x/y,ce=(x,y)=>-fl(-x,y),root=t=>{if(!t)return 0n;let a=0n,b=1n;while(b*b<t)b*=2n;while(b-a>1n){const m=(a+b)/2n;if(m*m>=t)b=m;else a=m;}return b;};
 if(c.length!==n||c.some((x,i)=>x!==c[n-1-i])||c.some(x=>typeof x!=='bigint'||x<0n)||small>U||large<U||d<0n||!Number.isSafeInteger(lo*1000)||!Number.isSafeInteger(hi*1000))throw Error('moments range');
 if(!Number.isSafeInteger(row)||row<0||row>=Math.ceil(n/2))throw Error("reflected row");const weight=(i,j)=>n*(Number(i===row)+Number(i===n-1-row)+Number(j===row)+Number(j===n-1-row));const A=c.map((x,i)=>c.map((y,j)=>Number(x)/1e12*(Number(y)/1e12)*Math.abs(i-j)/(n*n))),e=max(U-small,large-U),out={};
 const half=Math.ceil(n/2),width=Math.floor(Math.sqrt(L)),den=N*C**3n;
 for(const [p,signed,name,sgn]of [[2,false,'a2',1],[2,false,'negative2',-1]]){
  const P=BigInt(p),base=U**P;
  const rhs=A.map((row,i)=>row.reduce((s,w,j)=>{const z=n*w-1;return s-sgn*weight(i,j)*w*(signed?-p*z**(p-1):Math.sign(z)*p*Math.abs(z)**(p-1));},0));
  const H=A.map((row,i)=>[...row.map((v,j)=>v+Number(i===j)),rhs[i]]);
  for(let k=0;k<n;k++){let j=k;for(let i=k+1;i<n;i++)if(Math.abs(H[i][k])>Math.abs(H[j][k]))j=i;[H[j],H[k]]=[H[k],H[j]];const h=H[k][k];for(let a=k;a<=n;a++)H[k][a]/=h;for(let i=0;i<n;i++)if(i!==k){const v=H[i][k];for(let a=k;a<=n;a++)H[i][a]-=v*H[k][a];}}
  // Reflection averaging preserves validity and makes the two equal-site gradient bounds identical.
  const h=H.map((row,i)=>BigInt(Math.round((row[n]+H[n-1-i][n])*500000)));
  const costs=Array.from({length:1+4*half},()=>Array.from({length:n},()=>Array(n).fill(0n)));
  for(let lag=1;lag<n;lag++)for(let k=Math.max(1,lag-width);k<=Math.min(n-1,lag+width);k++){
   const g=Array(1+4*half).fill(0n);
   for(let i=0;i+lag<n;i++){const j=i+lag,z=c[i]*c[j]*BigInt(k)*U,x=fl(z*(C-20n),den),y=ce(z*(C+20n),den),u=x-U,hs=h[i]+h[j],hh=hs*U**(P-2n);
    const W=BigInt(weight(i,j)),SG=BigInt(sgn);const A0=abs(u),v=max(A0,abs(y-U)),maxFirst=W*P*v**(P-1n)+abs(hh),second=W*P*(P-1n)*v**(P-2n);
    const raw=SG*W*(signed?(-u)**P:A0**P)+hh*u+(y-x)*maxFirst;
    const slope=SG*W*(signed?-P*(-u)**(P-1n):P*(u<0n?-1n:u>0n?1n:0n)*A0**(P-1n))+hh;
    const B=x*slope,err=(y-x)*(maxFirst+y*second),low=B-err,high=B+err,absB=max(abs(low),abs(high));
    const v2=max(abs(fl(x*small*small,U*U)-U),abs(ce(y*large*large,U*U)-U)),H2=(sgn<0?0n:W)*P*(P-1n)*v2**(P-2n)*y*y;
    g[0]+=2n*raw;
    for(const site of [i,j])if(site<half){const r=1+4*site;g[r]+=high;g[r+1]-=low;g[r+2]+=absB;g[r+3]+=H2;}}
   for(let t=0;t<g.length;t++)costs[t][lag][k]=ce(g[t]*R,(t?N:N*N)*base);
  }
  const val=graph.maximize(n,L,costs.map(arr=>(i,j)=>arr[i][j])).best;
  const diag=h.reduce((s,t,i)=>s+BigInt(sgn*weight(i,i))*U**P-2n*t*U**(P-1n),0n);
  const raw=val[0]+ce(diag*R,N*N*base);let sq=0n,bound=0n,hess=0n;
  for(let i=0;i<half;i++){const j=1+4*i,x=max(val[j],val[j+1]);if(x<0n)throw Error('gradient sign');sq+=BigInt(2*i===n-1?1:2)*x*x;bound=max(bound,val[j+2]);hess=max(hess,val[j+3]);}
  const gain1=ce(2n*root(ce(d*sq,DU)),N),gain2=ce(d*bound,N*DU),gain3=ce((2n*U+e)**2n*d*hess,2n*U*U*N*DU);
  out[name]={upper:Number(ce((raw+gain1+gain2+gain3)*U,4n*R)),raw:String(raw),gradient:String(gain1),bilinear:String(gain2),hessian:String(gain3)};}
 return out;
}
module.exports={rowMoments};