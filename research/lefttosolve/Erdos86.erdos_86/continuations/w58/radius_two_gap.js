"use strict";
// node radius_two_gap.js ; no floating-point comparisons enter the certificate.
const ok=(b,m)=>{if(!b)throw Error(JSON.stringify(m));};
const pop=x=>{let p=0;for(;x;x&=x-1)++p;return p;};
const choose2=x=>x*(x-1)/2;
function geometry(n){
  const N=2**n,axes=Array.from({length:n},(_,i)=>i),edges=[];
  const ix=Array.from({length:N},()=>Array(n));
  for(const i of axes)for(let x=0;x<N;++x)if(!(x&(1<<i))){
    ix[x][i]=ix[x^(1<<i)][i]=edges.length;edges.push([x,i]);
  }
  const faces=[];
  for(let x=0;x<N;++x)for(const i of axes)if(!(x&(1<<i)))for(let j=i+1;j<n;++j)if(!(x&(1<<j)))
    faces.push([ix[x][i],ix[x^(1<<j)][i],ix[x][j],ix[x^(1<<i)][j]]);
  return {n,N,axes,edges,ix,faces};
}
function verify(G,E,x){
  const {n,N,axes,ix}=G,edge=(v,i)=>+E[ix[v][i]],deg=v=>axes.reduce((s,i)=>s+edge(v,i),0);
  const D=Math.min(...Array.from({length:N},(_,v)=>pop(x^v)<=2?deg(v):n));
  const R=axes.filter(i=>edge(x,i)),M=axes.filter(i=>!edge(x,i)),r=R.length,m=M.length;
  const A=2*n-3*D+1,L2=n*A;
  const arc=(i,j)=>i!==j&&edge(x^(1<<i),j),bi=(i,j)=>arc(i,j)&&arc(j,i);
  let localBudgets=0,aRoot=0,cRoot=0;
  for(const y of [x,...axes.map(i=>x^(1<<i))]){
    const RY=axes.filter(i=>edge(y,i)),MY=axes.filter(i=>!edge(y,i));
    let a=0,c=0;
    for(let h=0;h<RY.length;++h)for(let z=h+1;z<RY.length;++z){
      const i=RY[h],j=RY[z],missing=2-edge(y^(1<<i),j)-edge(y^(1<<j),i);
      ok(missing>=1,{n,x,y,i,j});a+=+(missing===2);
    }
    for(const i of RY)for(const j of MY)c+=1-edge(y^(1<<i),j);
    const cap=RY.reduce((s,i)=>s+n-deg(y^(1<<i)),0);
    ok(a+c===cap-choose2(RY.length)&&2*(a+c)<=L2,{n,x,y,a,c,cap,A,D});
    if(y===x){aRoot=a;cRoot=c;}++localBudgets;
  }
  const val=j=>({k:M.reduce((s,i)=>s+(bi(i,j)?1:0),0),N:M.reduce((s,i)=>s+(arc(j,i)?0:1),0),
     g:R.reduce((s,i)=>s+(arc(i,j)?0:1),0),alpha:R.reduce((s,i)=>s+(arc(j,i)?1:0),0)});
  const v=new Map(M.map(j=>[j,val(j)])),W=M.reduce((s,j)=>s+v.get(j).k,0);
  const S=M.reduce((s,j)=>s+v.get(j).k*v.get(j).N,0),alpha=M.reduce((s,j)=>s+v.get(j).alpha,0);
  let tri=0,triM=0,triRMM=0;
  for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)if(bi(i,j))for(let k=j+1;k<n;++k)if(bi(j,k)&&bi(i,k)){
    ++tri;const cm=[i,j,k].filter(v=>M.includes(v)).length;triM+=+(cm===3);triRMM+=+(cm===2);
  }
  ok(2*tri<=n*L2&&2*triM<=m*L2,{n,x,D,L2,tri,triM});
  ok(M.reduce((s,j)=>s+v.get(j).g,0)===cRoot,{n,x,cRoot});
  let sumDef=0,common=0;
  for(const j of M)for(const k of M)if(j<k&&bi(j,k)){
    const both=R.reduce((s,i)=>s+(bi(i,j)&&bi(i,k)?1:0),0);
    const lower=v.get(j).N+v.get(k).N-A-v.get(j).g-v.get(k).g;
    ok(both>=lower,{n,x,j,k,both,lower});common+=both;sumDef+=lower;
  }
  ok(common===triRMM&&2*S<=(n+m)*L2+A*W,{n,x,common,triRMM,S,W,D,L2});
  ok(W**3<=6*m*S*W+6*(m**3)*triM&&2*W**3<=12*m*S*W+6*m**4*L2,{n,x,W,m,S,triM});
  ok(2*alpha>=2*m*D-m*(m-1)-W,{n,x,alpha,D,W});
  let missingRm=0,demandR=0,demandM=0;
  for(const i of R){demandR+=choose2(M.reduce((s,j)=>s+(arc(i,j)?1:0),0));
    for(const j of M)missingRm+=n-deg(x^(1<<i)^(1<<j));
  }
  for(const j of M)demandM+=choose2(v.get(j).alpha);
  ok(missingRm>=demandR+demandM&&missingRm<=r*m*(n-D)&&demandR>=r*choose2(m)-m*cRoot,
    {n,x,missingRm,demandR,demandM,r,m,D,cRoot});
  ok(2*m*demandM>=alpha*alpha-m*alpha,{n,x,demandM,alpha,m});
  return localBudgets;
}
// Exact rational arithmetic for the coarse constants used in the proof.
const F=(a,b=1)=>[BigInt(a),BigInt(b)],add=(u,v)=>[u[0]*v[1]+v[0]*u[1],u[1]*v[1]],
 neg=u=>[-u[0],u[1]],sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>[u[0]*v[0],u[1]*v[1]],
 div=(u,v)=>{ok(v[0]>0n,"denominator");return [u[0]*v[1],u[1]*v[0]];},
 lt=(u,v)=>u[0]*v[1]<v[0]*u[1],pow=(u,d)=>[u[0]**BigInt(d),u[1]**BigInt(d)];
const h=F(1,100000),den=F(2,3),amin=F(4,100000),mhi=F(334,1000),mlo=F(333,1000),
 rhi=F(667,1000),rlo=F(666,1000),whi=F(15,1000),alow=F(475,1000);
const dmin=sub(den,h),rup=add(den,mul(F(3),h));
const constants=[
 lt(rlo,dmin),lt(rup,rhi),lt(mlo,sub(F(1),rup)),lt(sub(F(1),dmin),mhi),
 lt(add(div(add(F(1),mhi),F(2)),div(pow(mhi,2),F(2))),F(73,100)),
 lt(mul(F(6),mul(mhi,F(73,100))),F(15,10)),lt(mul(F(3),pow(mhi,4)),F(4,100)),
 lt(mul(F(4,100),amin),mul(whi,sub(pow(whi,2),mul(F(15,10),amin)))),
 lt(alow,sub(sub(dmin,div(mhi,F(2))),div(whi,mul(F(2),mlo)))),
 lt(add(add(sub(add(rhi,div(mhi,F(2))),div(pow(alow,2),mul(F(2),rhi))),div(amin,mul(F(2),rlo))),h),rlo)
];ok(constants.every(Boolean),"rational comparison");
const report={rationalComparisons:constants.length,cubes:[]};
for(let n=0;n<=4;++n){
  const G=geometry(n),N=G.N;
  const ctr={n,graphs:0,roots:0,localBudgets:0};
  const masks=n<=3?Array.from({length:2**G.edges.length},(_,k)=>BigInt(k)):[0n,0xe7dbe77en,0x6bd69bcdn,0x15031044n,0x300c3068n,0x6f9f54fcn];
  for(const mask of masks){
    const E=G.edges.map((_,i)=>Number((mask>>BigInt(i))&1n));
    if(G.faces.some(f=>f.every(e=>E[e]))){if(n===4)throw Error("invalid selected Q4 mask");continue;}
    ++ctr.graphs;
    for(let x=0;x<N;++x){ctr.localBudgets+=verify(G,E,x);++ctr.roots;}
  }
  report.cubes.push(ctr);
}
process.stdout.write(JSON.stringify(report,null,2)+"\n");
