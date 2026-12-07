"use strict";
// Exact Hasse derivatives test the lowest nonzero term after translating a polynomial.
function binomial(n,k) {
  let value=1;
  for (let j=1;j<=k;j++) value=value*(n-j+1)/j;
  return value;
}
function check(p,R) {
  const terms=[];
  for(let r=0;r<=R;r++) for(let i=0;i<=r;i++) terms.push([i,r-i]);
  const points=[];
  for(let u=0;u<p;u++) for(let v=0;v<p;v++) {
    const d=(v-u+p)%p;
    points.push(terms.map(([a,b])=>terms.map(([i,j])=>
      i<a||j<b?0:binomial(i,a)*binomial(j,b)*d**(i-a)*u**(j-b)%p)));
  }
  const subsets=Array.from({length:2**p},(_,m)=>Array.from({length:p},(_,u)=>u).filter(u=>(m>>u)&1));
  let comparisons=0,positiveSingularChecks=0;
  for(let n=1;n<p**terms.length;n++){
    let x=n,degree=0;
    const c=terms.map(([i,j])=>{const t=x%p; x=Math.floor(x/p); if(t)degree=Math.max(degree,i+j);return t;});
    const mult=points.map(derivatives=>{
      const index=derivatives.findIndex(row=>row.reduce((s,w,j)=>s+w*c[j],0)%p!==0);
      if(index<0)throw Error("nonzero polynomial lost after translation");
      return terms[index][0]+terms[index][1];
    });
    for(const A of subsets){
      let mass=0,singular=false;
      for(const u of A)for(const v of A){const m=mult[u*p+v];mass+=m;singular||=m>=2;}
      if(mass>degree*A.length)throw Error("multiplicity bound");
      comparisons++;if(singular)positiveSingularChecks++;
    }
  }
  return {field:p,maxDegree:R,comparisons,positiveSingularChecks};
}
console.log(JSON.stringify([check(3,3),check(5,2)],null,2));
