'use strict';

function run(n) {
  const V=1<<n,edges=[],idx=new Map();
  for(let i=0;i<n;++i)for(let x=0;x<V;++x)if(!(x&(1<<i))){
    idx.set(i*V+x,edges.length);edges.push([x,i]);}
  const id=(x,i)=>idx.get(i*V+(x&~(1<<i)));
  const sides=(x,i,j)=>[id(x,i),id(x,j),id(x^(1<<i),j),id(x^(1<<j),i)];
  const faces=[];
  for(let i=0;i<n;++i)for(let j=i+1;j<n;++j)for(let x=0;x<V;++x)
    if(!(x&((1<<i)|(1<<j))))faces.push(sides(x,i,j));
  const out={n,graphs:0,noTwo:0,localTriples:0,strongCases:0,numeratorChecks:0};
  const size=a=>a.reduce((s,v)=>s+v,0);
  for(let h=0;h<2**edges.length;++h){
    const take=e=>(h>>e)&1, fval=f=>size(f.map(take)),counts=faces.map(fval);
    if(counts.includes(4))continue;++out.graphs;
    const A=counts.filter(k=>k===2).length;
    if(!A)++out.noTwo;
    const J=edges.map(()=>[]),D=edges.map(()=>[]);
    for(const [e,[x,i]] of edges.entries())if(!take(e))for(let j=0;j<n;++j)if(j!==i){
      const a=fval(sides(x,i,j));
      if(a===0)J[e].push(j);if(a===3)D[e].push(j);
    }
    let shifted=0,product=0,cap=0,bad=0;
    for(const [e,[x,i]] of edges.entries()){
      const E=J[e].length,d=D[e].length;
      product+=E*d;cap+=E*(E-1)/2;
      for(const j of J[e])shifted+=D[id(x^(1<<j),i)].length;
      for(let j=0;j<n;++j)for(let k=j+1;k<n;++k)if(j!==i&&k!==i){
        ++out.localTriples;
        // Six two-faces in the three-cube through this edge.
        const a=[i,j,k],cnt=[];
        for(let q=0;q<3;++q){const b=a[(q+1)%3],c=a[(q+2)%3];
          for(const y of [x,x^(1<<a[q])])cnt.push(fval(sides(y,b,c)));}
        const arcs=Number(J[e].includes(j)&&D[id(x^(1<<j),i)].includes(k))+
          Number(J[e].includes(k)&&D[id(x^(1<<k),i)].includes(j));
        if(cnt.includes(2)){++bad;}else{
          ++out.strongCases;
          if(arcs>Number(J[e].includes(j)&&J[e].includes(k)))throw Error('uncorrected local digraph');
        }
      }
    }
    if(shifted!==product||product>cap+2*bad||bad>12*(n-2)*A)throw Error('global directed incidence');
    if(2*product>2*cap+48*(n-2)*A)throw Error('variance numerator');
    ++out.numeratorChecks;
  }
  return out;
}
console.log(JSON.stringify([run(2),run(3)],null,2));
