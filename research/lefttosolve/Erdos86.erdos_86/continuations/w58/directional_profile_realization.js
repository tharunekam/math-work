'use strict';

function requireTrue(condition, message) {
  if (!condition) throw new Error(message);
}
function parity(x) {
  let b=0;
  while (x) { b^=1; x&=x-1; }
  return b;
}
function base(x,i) { return 1-2*parity(x&((1<<i)-1)); }
function words(alphabet,length,visit,word=[]) {
  if (word.length===length) { visit(word); return; }
  for (const a of alphabet) { word.push(a); words(alphabet,length,visit,word); word.pop(); }
}
function smallProfiles(n) {
  const V=2**n,N=V/2, profiles=new Map();
  let gauges=0,squareProducts=0;
  for(let signs=0;signs<2**V;++signs) {
    const row=Array(n).fill(0);
    const edge=(x,i)=>base(x,i)*(1-2*((signs>>>x)&1))*(1-2*((signs>>>(x^(1<<i)))&1));
    for(let i=0;i<n;++i) for(let x=0;x<V;++x) if(!(x&(1<<i))) {
      row[i]+=edge(x,i);
      for(let j=0;j<i;++j) if(!(x&(1<<j))) {
        requireTrue(edge(x,i)*edge(x,j)*edge(x^(1<<i),j)*edge(x^(1<<j),i)===-1,'odd square');
        ++squareProducts;
      }
    }
    requireTrue(row.reduce((sum,z)=>sum+z*z,0)<=N*N,'orthogonal bias bound');
    const count=row.map(z=>(N+z)/2);
    if(n>=3) requireTrue(count.every(c=>c%2===count[0]%2),'count parity');
    profiles.set(row.join(','),row);++gauges;
  }
  let supportChecks=0, vertexMomentChecks=0;
  words([-2,-1,0,1,2],n,weights=>{
    const h=Math.max(...Array.from(profiles.values(),b=>b.reduce((r,z,i)=>r+weights[i]*z,0)));
    let rademacher=0;
    const b=Array(n).fill(0);
    for(let y=0;y<V;++y) {
      const eps=Array.from({length:n},(_,i)=>1-2*((y>>>i)&1));
      const total=eps.reduce((r,z,i)=>r+weights[i]*z,0), t=total<0?-1:1;
      rademacher+=Math.abs(total);
      eps.forEach((x,i)=>b[i]+=t*x);
    }
    requireTrue(V*h>=N*rademacher,'weighted support containment');
    requireTrue(2*rademacher*rademacher>=V*V*weights.reduce((r,z)=>r+z*z,0),'Rademacher inradius');
    const even=Array.from({length:V},(_,x)=>x).filter(x=>!parity(x));
    const odd=Array.from({length:V},(_,x)=>x).filter(parity);
    const sums=Array(n).fill(0);
    for(let signed=0;signed<2**N;++signed) {
      const g=Array(V).fill(0);
      even.forEach((x,k)=>g[x]=1-2*((signed>>>k)&1));
      for(const y of odd) {
        const pre=weights.map((_,i)=>base(y,i)*g[y^(1<<i)]);
        const score=pre.reduce((r,z,i)=>r+z*weights[i],0), sign=score<0?-1:1;
        pre.forEach((z,i)=>sums[i]+=sign*z);
      }
    }
    requireTrue(sums.every((z,i)=>z*V===(2**N)*N*b[i]),'edgewise moment body');
    ++vertexMomentChecks;++supportChecks;
  });
  return {n,gauges,distinctProfiles:profiles.size,squareProducts,supportChecks,vertexMomentChecks};
}
function integerCorrections() {
  let cases=0;
  for(let n=2;n<=7;++n) {
    for(const s of [0,1]) words([-2+s,s,2+s],n,delta=>{
      const a=delta.map(v=>(s-v)/2), a0=s-a.reduce((p,q)=>p+q,0);
      for(let i=0;i<n;++i)requireTrue(a0+a.reduce((r,z,j)=>r+(i===j?-z:z),0)===delta[i],'integer star basis');
      ++cases;
    });
  }
  return {cases};
}
function winnerCheck(ell,T) {
  const dimension=ell*T, points=2**dimension,groupMask=2**ell-1;
  const count=Array(T).fill(0),piv=Array(dimension).fill(0), labels=[];
  for(let x=0;x<points;++x) {
    let champion=0,value=x&groupMask;
    for(let j=1;j<T;++j) {
      const y=(x>>>(ell*j))&groupMask;
      if(y>value){value=y;champion=j;}
    }
    labels.push(champion);++count[champion];
  }
  for(let x=0;x<points;++x)for(let i=0;i<dimension;++i) {
    const other=labels[x^(1<<i)],here=labels[x],g=Math.floor(i/ell);
    if(here!==other) {
      requireTrue(here===g || other===g,'winner boundary endpoints');
      ++piv[i];
    }
  }
  for(let i=0;i<dimension;++i) requireTrue(piv[i]<=2*count[Math.floor(i/ell)],'directional boundary');
  for(const c of count)requireTrue(c*T*(2**ell)<=points*(2**ell+T*(T-1)),'maximum cell mass');
  return {ell,T,points,maxMassNumerator:Math.max(...count),maxBoundaryNumerator:Math.max(...piv)};
}
function actualAdjustments(n,M) {
  const V=2**n,N=V/2,fixed=new Int8Array(V), centers=[], edges=[];
  const closed=x=>[x,...Array.from({length:n},(_,i)=>x^(1<<i))];
  const put=(x,s)=>{requireTrue(!fixed[x] || fixed[x]===s,'consistent reserved sign');fixed[x]=s;};
  let cursor=0;
  for(let i=0;i<n;++i) {
    let found=false;
    for(let z=0;z<V&&!found;++z) {
      const x=(z+cursor)%V,y=x^(1<<i);
      if(x&(1<<i))continue;
      if([...closed(x),...closed(y)].some(v=>fixed[v]))continue;
      put(x,1);put(y,-base(x,i));
      for(let j=0;j<n;++j) if(i!==j) {
        put(x^(1<<j),-base(x,j)*fixed[x]);put(y^(1<<j),-base(y,j)*fixed[y]);
      }
      edges.push(x);cursor=(x+131)%V;found=true;
    }
    requireTrue(found,'protected edge layout');
  }
  for(let t=0;t<=n;++t) {
    centers[t]=[];
    for(let z=1;z<V&&centers[t].length<M;++z) {
      if(!parity(z) || closed(z).some(v=>fixed[v]))continue;
      const k=centers[t].length;
      put(z,k<M/2?-1:1);
      for(let i=0;i<n;++i)put(z^(1<<i),base(z,i)*(t===i?-1:1));
      centers[t].push(z);
    }
    requireTrue(centers[t].length===M,'reserved center layout');
  }
  let state=4321;
  const gauge=Int8Array.from(fixed,v=>{
    state=(Math.imul(1664525,state)+1013904223)>>>0;
    return v || (state>>>31?1:-1);
  });
  const extra=new Set();
  const edge=(x,i)=>extra.has(i*V+(x&~(1<<i))) ? 1 : base(x,i)*gauge[x]*gauge[x^(1<<i)];
  function counts() {
    const c=Array(n).fill(0);
    for(let i=0;i<n;++i)for(let x=0;x<V;++x)if(!(x&(1<<i))&&edge(x,i)>0)++c[i];
    return c;
  }
  const initial=counts(), delta=Array(n).fill(0);
  for(let t=0;t<=n;++t) {
    const step=(t%3)-1;
    if(!step)continue;
    const z=centers[t][step>0?0:M/2];gauge[z]*=-1;
    for(let i=0;i<n;++i)delta[i]+=step*(t===i?-1:1);
  }
  requireTrue(counts().every((z,i)=>z===initial[i]+delta[i]),'actual star correction');
  for(let i=0;i<n;i+=2) {
    requireTrue(edge(edges[i],i)===-1,'protected initial absence');
    extra.add(i*V+edges[i]);++delta[i];
  }
  const final=counts();requireTrue(final.every((z,i)=>z===initial[i]+delta[i]),'individual parity adjustments');
  let odd=0,two=0;
  for(let i=0;i<n;++i) for(let j=0;j<i;++j) for(let x=0;x<V;++x) if(!(x&((1<<i)|(1<<j)))) {
    const sum=edge(x,i)+edge(x,j)+edge(x^(1<<i),j)+edge(x^(1<<j),i);
    requireTrue(Math.abs(sum)<4,'actual covered and C4-free');
    if(sum===0)++two;else ++odd;
  }
  requireTrue(two===extra.size*(n-1),'exactly modified faces');
  return {n,M,geometricEdgesPerDirection:N,reservedStars:(n+1)*M,protectedEdges:n,inserted:extra.size,oddFaces:odd,twoEdgeFaces:two};
}
function dyadicMix() {
  const k=2,m=1,n=k+m+1,mask=(1<<k)-1;
  let cases=0,faces=0;
  for(let a=0;a<16;++a)for(let b=0;b<16;++b) {
    const signs=[a,b],counts=Array(n).fill(0),expect=Array(k).fill(0);
    for(let z=0;z<2;++z)for(let i=0;i<k;++i)for(let x=0;x<4;++x) {
      if(x&(1<<i))continue;
      const p=1-2*((signs[z]>>>x)&1),q=1-2*((signs[z]>>>(x^(1<<i)))&1);
      if(base(x,i)*p*q>0)expect[i]+=2;
    }
    const g=v=>{
      const x=v&mask,z=(v>>>k)&1,w=(v>>>(k+m))&1;
      return (1-2*((signs[z]>>>x)&1))*(1-2*(z*w));
    };
    const edge=(v,i)=>base(v,i)*g(v)*g(v^(1<<i));
    for(let i=0;i<n;++i)for(let v=0;v<2**n;++v)if(!(v&(1<<i))) {
      if(edge(v,i)>0)++counts[i];
      for(let j=0;j<i;++j)if(!(v&(1<<j))) {
        requireTrue(edge(v,i)*edge(v,j)*edge(v^(1<<i),j)*edge(v^(1<<j),i)===-1,'mixed odd signs');++faces;
      }
    }
    requireTrue(counts.every((z,i)=>z===(i<k?expect[i]:2**(n-2))),'exact boundary mixture');++cases;
  }
  return {cases,faces};
}
function physicalFlow() {
  // Duplicate the seven points of the Fano plane and use ten copies of each line.
  const q=70,N=14,t=3;
  const present=Array.from({length:q},(_,s)=>Array.from({length:N},(_,e)=>
    [0,1,3].includes((Math.floor(e/2)-s%7+7)%7)));
  const row=(s)=>present[s].map((v,e)=>v?e:-1).filter(e=>e>=0);
  const rows=Array.from({length:q},(_,s)=>row(s));
  const d=Array.from({length:N},(_,e)=>present.filter(r=>r[e]).length);
  requireTrue(d.every(z=>z===30),'point multiplicity');
  const overlaps=rows.map((r,s)=>rows.map((u,k)=>r.filter(e=>present[k][e])));
  requireTrue(overlaps.every(r=>r.every(z=>z.length===2 || z.length===6)),'line intersections');
  function integral(demand) {
    const capacities=[];
    const m=q+N+2, source=m-2,sink=m-1;
    for(let i=0;i<m;++i)capacities.push(new Int16Array(m));
    for(let s=0;s<q;++s) {
      capacities[source][s]=t;
      for(const e of rows[s])capacities[s][q+e]=1;
    }
    for(let e=0;e<N;++e) capacities[q+e][sink]=demand[e];
    let flow=0;
    while(true) {
      const parent=Array(m).fill(-1),queue=[source];
      parent[source]=source;
      for(let k=0;k<queue.length && parent[sink]<0;++k) {
        const u=queue[k];
        for(let v=0;v<m;++v)if(parent[v]<0 && capacities[u][v]>0){parent[v]=u;queue.push(v);}
      }
      if(parent[sink]<0)break;
      for(let v=sink;v!==source;v=parent[v]){--capacities[parent[v]][v];++capacities[v][parent[v]];}
      ++flow;
    }
    requireTrue(flow===q*t,'integral feasibility');
    for(let s=0;s<q;++s)requireTrue(rows[s].reduce((a,e)=>a+capacities[q+e][s],0)===t,'actual integral row');
    for(let e=0;e<N;++e)requireTrue(present.reduce((a,_,s)=>a+capacities[q+e][s],0)===demand[e],'actual integral column');
  }
  const scale=30*q*6;
  let cases=0,min=scale,max=0;
  for(let a=0;a<N;++a)for(let b=0;b<N;++b)if(a!==b) {
    const demand=d.map(x=>x/2);++demand[a];--demand[b];
    const errors=rows.map(r=>30*t-r.reduce((z,e)=>z+demand[e],0));
    const x=present.map(r=>r.map((v,e)=>v?demand[e]*q*6:0));
    for(let s=0;s<q;++s)for(let k=s+1;k<q;++k) {
      const intersection=overlaps[s][k],amount=(errors[s]-errors[k])*6/intersection.length;
      for(const e of intersection){x[s][e]+=amount;x[k][e]-=amount;}
    }
    for(let s=0;s<q;++s) {
      requireTrue(x[s].reduce((u,v)=>u+v,0)===scale*t,'adjusted slot sum');
      for(const e of rows[s]){min=Math.min(min,x[s][e]);max=Math.max(max,x[s][e]);}
    }
    for(let e=0;e<N;++e)requireTrue(x.reduce((z,r)=>z+r[e],0)===scale*demand[e],'adjusted point sum');
    integral(demand);++cases;
  }
  requireTrue(0<=min && max<=scale,'fractional capacities');
  return {cases,slots:q,columns:N,demandPerSlot:t,commonDenominator:scale,smallestFreeEntry:min,largestFreeEntry:max};
}
console.log(JSON.stringify({physicalFlow:physicalFlow(),dyadicMixtures:dyadicMix(),profiles:[2,3].map(smallProfiles),basis:integerCorrections(),partitions:[[2,3],[3,3],[3,4]].map(([ell,T])=>winnerCheck(ell,T)),cube:actualAdjustments(13,4)},null,2));
