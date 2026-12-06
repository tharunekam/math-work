"use strict";

function check(x,label) { if(!x) throw Error(label); }

function geometry(n){
  const N=1<<n, geom=[];
  for(let i=0;i<n;i++)for(let j=0;j<i;j++)for(let x=0;x<N;x++)
    if(!(x&((1<<i)|(1<<j)))) geom.push({x,i,j});
  return geom;
}

function auditOrdered(m){
  const f=geometry(m),levels=m*(m+1)/2,targets=new Map();
  for(let i=0;i<m;i++)for(let x=0;x<1<<m;x++)if(!(x&(1<<i))){
    let a=0,b=0;
    for(let j=0;j<m;j++)if(x&(1<<j)){if(j<i)a++;else if(j>i)b++;}
    targets.set(i+":"+x,(a+b)*(a+b+1)/2+a);
  }
  const edge=(mask,x,i)=>(mask>>targets.get(i+":"+(x&~(1<<i))))&1;
  let graphCount=0;const sizes=[];
  for(let mask=0;mask<1<<levels;mask++){
    const z=f.map(({x,i,j})=>edge(mask,x,i)+edge(mask,x^(1<<j),i)+edge(mask,x,j)+edge(mask,x^(1<<i),j));
    if(z.includes(4))continue;
    sizes.push(z);graphCount++;
  }
  // At m=5 use a deterministic set of pairs; m<=4 is exhaustive.
  const step=m>4?Math.max(1,Math.floor(sizes.length/96)):1;
  let pairs=0,above=0,allMiddle=0,clean=0;
  const alphaNum=2*((1<<(m-1))-1),alphaDen=(m-1)*(1<<(m-1));
  for(let a=0;a<sizes.length;a+=step)for(let b=0;b<sizes.length;b+=step){
    const A=sizes[a],B=sizes[b]; let min=10,D=0,holes=0,wrong=0;
    for(let k=0;k<f.length;k++){
      const t=A[k]+B[k], e=+(A[k]===0)+ +(B[k]===0);
      D+=t-4;holes+=e;min=Math.min(min,t);wrong+=+(t!==4||e>0);
    }
    check((D+2*holes)*alphaDen<=4*f.length*alphaNum,"summed ordered price");pairs++;
    if(min<4)continue;
    above++;allMiddle+=+(D===0);clean+=+(wrong===0);
    check(wrong<=D+holes&&wrong*alphaDen<=4*f.length*alphaNum,"integer bad-face budget");
  }
  return {dimension:m,graphCount,step,pairs,above,allMiddle,clean};
}

function restriction(m,k) {
  const f=geometry(m),N=1<<m,counts=Array(f.length).fill(0);let cubes=0;
  for(let dirs=0;dirs<N;dirs++) {
    let s=0;
    for(let j=0;j<m;j++)s+=(dirs>>j)&1;
    if(s!==k)continue;
    for(let root=0;root<N;root++)if(!(root&dirs)){
      cubes++;
      for(let t=0;t<f.length;t++){
        const {x,i,j}=f[t];
        if((dirs&(1<<i))&&(dirs&(1<<j))&&(x&(N-1-dirs))===root)counts[t]++;
      }
    }
  }
  check(counts.every(c=>c===counts[0]),"uniform square multiplicities");
  check(f.length*counts[0]===cubes*k*(k-1)/2*(1<<(k-2)),"uniform face composition");
  return {m,k,cubes,squares:f.length,timesEach:counts[0]};
}

function smallMoment(){
  const f=geometry(3),N=8,edges=new Map();
  for(let i=0;i<3;i++)for(let x=0;x<N;x++)if(!(x&(1<<i)))edges.set(i+":"+x,edges.size);
  const arr=[];for(let mask=0;mask<4096;mask++){
    const edge=(x,i)=>(mask>>edges.get(i+":"+(x&~(1<<i))))&1;
    const z=f.map(({x,i,j})=>edge(x,i)+edge(x^(1<<j),i)+edge(x,j)+edge(x^(1<<i),j));
    if(!z.includes(4))arr.push(z);
  }
  let state=9871235,tests=0;
  const next=()=>{state=(Math.imul(1664525,state)+1013904223)>>>0;return arr[state%arr.length];};
  for(let k=1;k<=3;k++)for(let t=0;t<20000;t++){
    const rows=Array.from({length:k},next),bad=f.filter((_,j)=>rows.reduce((s,z)=>s+z[j],0)<=2*k).length;
    const g=Math.max(0,f.length-(2*k+1)*bad);
    check(3*g*g<=4*k*k*f.length*(f.length+2*bad),"small K physical moment");tests++;
  }return tests;
}

const smallKMoments=smallMoment();
const ordered=[2,3,4,5].map(auditOrdered), restrictions=[];
for(let m=2;m<=6;m++)for(let k=2;k<=m;k++)restrictions.push(restriction(m,k));
console.log(JSON.stringify({ordered,restrictions,smallKMoments},null,2));
