'use strict';
const mod=(x,p)=>((x%p)+p)%p;
function demand(ok,msg){if(!ok)throw Error(msg);}
function inverse(a,p){let b=1,k=p-2;while(k){if(k%2)b=mod(b*a,p);a=mod(a*a,p);k=Math.floor(k/2);}return b;}
function lawSpace(S,p,minimum=null){
  const n=S.length, known=minimum===null?Math.min(n,2):minimum, reduced=Array(n).fill(null), first=new Map();
  let rank=0;
  function add(relation){
    for(let i=0;i<n;i++)if(relation[i]){
      if(!reduced[i]){
        const norm=inverse(relation[i],p);for(let j=i;j<n;j++)relation[j]=mod(relation[j]*norm,p);
        reduced[i]=relation;rank++;return;
      }
      const c=relation[i];for(let j=i;j<n;j++)relation[j]=mod(relation[j]-c*reduced[i][j],p);
    }
  }
  scan:for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++)for(let l=k;l<n;l++){
    if(rank===n-known)break scan;
    const x=mod(S[i]+S[j]+S[k]+S[l],p),now=[i,j,k,l],prev=first.get(x);
    if(!prev){first.set(x,now);continue;}
    const rel=Array(n).fill(0);
    for(const a of now)rel[a]++;for(const a of prev)rel[a]--;
    add(rel.map(v=>mod(v,p)));
  }
  const basis=[];
  for(let free=0;free<n;free++)if(!reduced[free]){
    const v=Array(n).fill(0);v[free]=1;
    for(let i=n-1;i>=0;i--)if(reduced[i]){
      let z=0;for(let j=i+1;j<n;j++)z+=reduced[i][j]*v[j];v[i]=mod(-z,p);
    }
    basis.push(v);
  }
  return basis;
}
function run(S,p,minimum=null){
  const n=S.length,T=new Set();for(const a of S)for(const b of S)T.add(mod(a-b,p));
  const centers=[],used=new Set();
  for(let c=0;c<p;c++)if(S.every(x=>!used.has(mod(c+x,p)))){
    centers.push(c);for(const x of S)used.add(mod(x+c,p));
  }
  demand(centers[0]===0&&centers.length*n<=p,'disjoint packing');
  const label=Array.from({length:p},(_,x)=>centers.findIndex(c=>T.has(mod(x-c,p))));
  demand(label.every(i=>i>=0)&&[...T].every(x=>label[x]===0),'prioritized cover');
  const basis=lawSpace(S,p,minimum);
  demand(basis.length<=centers.length**2+1,'uniform rank cap');
  let inspected=0,edgeCount=0;
  for(const f of basis){
    const g=new Map();
    for(let i=0;i<n;i++)for(let j=0;j<n;j++){
      const t=mod(S[i]-S[j],p),v=mod(f[i]-f[j],p);
      demand(!g.has(t)||g.get(t)===v,'difference law');g.set(t,v);
    }
    const edges=new Map(),F=label.map((i,x)=>g.get(mod(x-centers[i],p)));
    for(let x=0;x<p;x++){
      const v=mod(x+1,p),key=label[x]+','+label[v],increment=mod(F[v]-F[x],p);
      demand(!edges.has(key)||edges.get(key)===increment,'identical directed edge code');
      edges.set(key,increment);
    }
    const path=[0];for(let x=0;x<p;x++)path.push(mod(path[x]+edges.get(label[x]+','+label[(x+1)%p]),p));
    demand(path[p]===0,'closes cyclically');
    for(let i=0;i<n;i++)demand(mod(f[0]+path[mod(S[i]-S[0],p)],p)===f[i],'original value');
    inspected+=n;edgeCount=edges.size;
  }
  return {size:n,centers:centers.length,directedEdges:edgeCount,dimension:basis.length,inspected};
}
let cases=0,values=0,basisVectors=0,nonlinear=0;const breakdown=[];
for(const p of [2,3,5,7,11,13]){
  let count=0,dim=0;
  for(let mask=1;mask<(1<<p);mask++){
    const S=Array.from({length:p},(_,x)=>x).filter(x=>mask>>x&1),r=run(S,p);
    count++;cases++;values+=r.inspected;basisVectors+=r.dimension;dim=Math.max(dim,r.dimension);
    if(r.dimension>Math.min(2,S.length))nonlinear++;
  }
  breakdown.push({p,nonemptyDomains:count,largestSpaceDimension:dim});
}
let trip=0,tripNonlinear=0;
for(const prime of [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97]){
  for(let r=2;r<prime;r++){
    const res=run([0,1,r],prime);trip++;if(res.dimension===3)tripNonlinear++;
  }
}
const p=2017,base=41,A=7,B=7;
demand(4*(A-1)<base&&4*(A-1+base*(B-1))<p,'four-sum proper digit model');
const digits=[];for(let b=0;b<B;b++)for(let a=0;a<A;a++)digits.push(a+base*b);
const large=run(digits,p,3);
demand(large.dimension===3,'independent constant and two digit maps');
const out={complete_domain_and_map_space_replay:{primes:breakdown,nonemptyDomains:cases,completeBasisVectors:basisVectors,checkedRestrictedOutputs:values,domainsWithDimensionAboveAffine:nonlinear},normalizedTripleReplay:{throughPrime:97,domains:trip,nonlinear:tripNonlinear},nonlinearTwoDigitSpace:{prime:p,radix:base,digits:[A,B],...large}};
console.log(JSON.stringify(out,null,2));
