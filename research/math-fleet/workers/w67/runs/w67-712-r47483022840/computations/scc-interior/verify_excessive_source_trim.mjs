const sum=(a,f)=>a.reduce((v,x,i)=>v+f(x,i),0),abs=Math.abs;
let instances=0,hessianCases=0,kktRemoved=0,strictLoss=0;
for(const [n,m] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(const seed of [0,1]){
 const p=Array.from({length:n},(_,i)=>1+(i+seed)%3),q=Array.from({length:m},(_,j)=>1+(2*j+seed)%3),w=[...p,...q];
 const X=p.map((_,i)=>q.map((_,j)=>(mask>>(i*m+j))&1));const faces=new Map();for(let i=0;i<n;i++)for(let k=0;k<i;k++)for(let j=0;j<m;j++)for(let l=0;l<j;l++)if(X[i][j]===X[k][l]&&X[k][j]===X[i][l]&&X[i][j]!==X[i][l]){const vs=[k,i,n+l,n+j],pick=(mask+i+j+k+l+seed)%4,face=vs.filter((v,t)=>t!==pick);faces.set(face.join(),face);}
 for(const t of [1,2,3]){const calc=(gone)=>{
  const weights=w.map((v,i)=>gone&(1<<i)?0:v),u=w.map((_,v)=>v<n?sum(q,(x,j)=>X[v][j]*weights[n+j]):sum(p,(x,i)=>(1-X[i][v-n])*weights[i])),r=u.map(v=>Math.max(0,t-v)),I=w.map((_,v)=>v<n?sum(q,(x,j)=>(1-X[v][j])*weights[n+j]*r[n+j]):sum(p,(x,i)=>X[i][v-n]*weights[i]*r[i]));
  let M=0,margin=w.map(()=>0);for(const [i,j,k] of faces.values()){M+=weights[i]*weights[j]*weights[k];margin[i]+=weights[j]*weights[k];margin[j]+=weights[i]*weights[k];margin[k]+=weights[i]*weights[j];}const D=sum(weights,(x,i)=>x*r[i]*r[i]),Z=sum(weights,(x,i)=>x*r[i]);return {u,r,I,M,margin,D,Z,P:3*D+8*M,err:r.map((z,i)=>6*I[i]-3*z*z-8*margin[i])};};
  const o=calc(0);for(let gone=1;gone<(1<<n);gone++){if(p.some((v,i)=>(gone&(1<<i))&&o.u[i]<=t))continue;
   const z=calc(gone),ds=q.map((v,j)=>sum(p,(x,i)=>(gone&(1<<i))?(1-X[i][j])*x:0)),sm=sum(p,(v,i)=>(gone&(1<<i))?v:0),ep=sum(q,(v,j)=>v*ds[j]),err=sum(p,(v,i)=>(gone&(1<<i))?v*o.err[i]:0);
   let doubleM=0,good=true;for(let i=0;i<n;i++)if(gone&(1<<i))for(let k=0;k<i;k++)if(gone&(1<<k)){
    const sel=sum(q,(v,j)=>faces.has([k,i,n+j].join())?v:0);doubleM+=p[i]*p[k]*sel;
    const dist=sum(q,(v,j)=>X[i][j]!==X[k][j]?v:0);if(8*sel>3*dist)good=false;
   }
   const variance=sum(q,(v,j)=>v*(z.r[n+j]**2-o.r[n+j]**2-2*o.r[n+j]*ds[j]));
   if(variance<0||variance>sum(q,(v,j)=>v*ds[j]**2)||z.P-o.P!==3*variance+8*doubleM+err)throw Error("exact score transfer");
   if(z.Z<o.Z||z.Z-o.Z>ep)throw Error("residual first moment");
   const loss=o.M-z.M,change=sum(w,(v,i)=>(gone&(1<<i))?0:v*abs(z.err[i]-o.err[i]));
   if(change>12*t*ep+16*loss)throw Error("aggregate marginal change");
   if(good){hessianCases++;if(z.P-o.P-err>3*sm*ep)throw Error("quadratic mass deletion");}
   if(p.every((v,i)=>!(gone&(1<<i))||o.err[i]===0)){kktRemoved++;if(change>24*t*ep)throw Error("stationary deletion");}
   if(loss>0)strictLoss++;instances++;
  }
 }
}
console.log(JSON.stringify({instances,hessianCases,kktRemoved,strictLoss},null,2));
