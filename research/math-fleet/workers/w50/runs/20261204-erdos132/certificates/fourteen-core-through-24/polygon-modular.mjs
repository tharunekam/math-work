function modularPolygon(n, center, removed, extra) {
  const order=2*n, vertices=Array.from({length:n},(_,j)=>j).filter(j=>j!==removed);
  const mod=(a,p)=>(a%p+p)%p;
  function prime(p){if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true;}
  function power(x,k,p){let v=1;for(;k;k=Math.floor(k/2)){if(k%2)v=v*x%p;x=x*x%p;}return v;}
  function prepare(start) {
    let p=start+mod(1-start,order);
    while(!prime(p))p+=order;
    let beta=2;
    while(true){const x=power(beta++,(p-1)/order,p);
      const t=[1];for(let i=1;i<order;i++)t.push(t.at(-1)*x%p);
      if(new Set(t).size===order){
        const C=k=>mod(t[mod(k,order)]+t[mod(-k,order)],p);
        const old=Array.from({length:Math.floor(n/2)},(_,i)=>mod(2-C(2*i+2),p));if(center)old.push(1);
        if(new Set(old).size!==7)throw Error('bad reduction of palette');
        return {p,C,old};
      }
    }
  }
  const fields=[prepare(20000),prepare(40000),prepare(60000)];
  const ringSum=(a,b,s)=>a.map((v,i)=>v+s*b[i]);
  const z=(i,c=1)=>Array.from({length:order},(_,j)=>mod(i,order)===j?c:0);
  const exactC=i=>ringSum(z(i),z(-i),1);
  const exactL=Array.from({length:Math.floor(n/2)},(_,i)=>ringSum(z(0,2),exactC(2*i+2),-1));
  if(center)exactL.push(z(0));
  // Coefficients in increasing degree for the ordinary cyclotomic polynomials Φ_26, Φ_28, Φ_30.
  const phi={13:[1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1],14:[1,0,-1,0,1,0,-1,0,1,0,-1,0,1],15:[1,1,0,-1,-1,-1,0,1,1]}[n];
  function zero(v){const q=v.slice();for(let i=q.length-1;i>=phi.length-1;i--){
    const t=q[i];for(let j=0;j<phi.length;j++)q[i-phi.length+1+j]-=t*phi[j];}return q.every(x=>x===0);}
  let tested=0,passedReduction=0,provedUnit=0,midpoint=0;const remaining=[];
  for(let axis=0;axis<n;axis++){
    const bins=[...new Set(vertices.map(j=>Math.min(mod(axis-2*j,order),mod(2*j-axis,order))))];
    for(let j=0;j<bins.length;j++)for(let i=0;i<j;i++)for(let u=0;u<7;u++)for(let v=0;v<7;v++){
      if(u===v)continue;tested++;
      let ok=true;
      for(const {p,C,old} of fields){
        const X=mod(old[u]-old[v],p),Y=mod(C(bins[j])-C(bins[i]),p);
        if(!Y||!X)throw Error('noninjective specialization');
        const b=X*power(Y,p-2,p)%p;
        const spoke=k=>mod(1+b*b-b*C(k),p);
        if(spoke(bins[i])!==old[u]){ok=false;break;}
        const values=new Set([...old,...vertices.map(j=>spoke(axis-2*j))]);
        values.delete(0); // preserve positions coinciding with a core vertex as potential candidates
        if(center)values.add(b*b%p);
        if(values.size>7+extra){ok=false;break;}
      }
      if(!ok)continue;passedReduction++;
      const X=ringSum(exactL[u],exactL[v],-1),Y=ringSum(exactC(bins[j]),exactC(bins[i]),-1);
      let sign=0;if(zero(ringSum(X,Y,-1)))sign=1;else if(zero(ringSum(X,Y,1)))sign=-1;
      if(sign){
        provedUnit++;const phase=mod(axis+(sign<0?n:0),order);
        if(phase%2)midpoint++;
      }else remaining.push([axis,bins[i],bins[j],u,v]);
    }
  }
  return {n,extra,primes:fields.map(f=>f.p),tested,passedReduction,provedUnit,midpoint,
    unresolved:remaining.length,samples:remaining.slice(0,4)};
}
const out=[[13,true,-1],[14,false,-1],[15,false,0]].map(args=>modularPolygon(...args,4));
console.log(JSON.stringify(out,null,2));
