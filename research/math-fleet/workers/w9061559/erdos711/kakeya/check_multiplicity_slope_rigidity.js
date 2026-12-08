"use strict";
function audit(){
  const out={polynomials:0,gridSites:0,positiveMultiplicities:0,derivativeChecks:0,nontrivialDerivativeChecks:0,sharpGridControls:0,lineFamilies:0,fieldLines:0,dimensionRatios:0,multiplicityThresholds:0,shearChecks:0,failures:0};
  const ok=(x,m)=>{if(!x)throw Error(m)};
  let seed=97031;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
  const mod=(x,p)=>((x%p)+p)%p;
  const sum=a=>a.reduce((x,y)=>x+y,0),key=a=>a.join(",");
  const binom=(n,k)=>{if(k<0||k>n)return 0n;let z=1n;for(let j=1;j<=k;j++)z=z*BigInt(n-j+1)/BigInt(j);return z};
  const pow=(x,n,p)=>{let r=1;while(n-- >0)r=r*x%p;return r};
  function grid(p,h){return Array.from({length:p**h},(_,i)=>Array.from({length:h},(_,j)=>Math.floor(i/p**j)%p))}
  function exps(h,d){if(!h)return [[]];let a=[];for(let j=0;j<=d;j++)for(const b of exps(h-1,d-j))a.push([j,...b]);return a}
  function degree(P){return Math.max(...P.map(a=>sum(a.e)))}
  function deriv(P,b,p){
    let a=[];
    for(const {e,c} of P){if(e.some((x,j)=>x<b[j]))continue;
      let v=c;for(let j=0;j<e.length;j++)v=v*Number(binom(e[j],b[j])%BigInt(p))%p;
      if(v)a.push({e:e.map((x,j)=>x-b[j]),c:v});
    }
    return a;
  }
  function ev(P,z,p){return mod(P.reduce((a,{e,c})=>a+c*e.reduce((v,x,j)=>v*pow(z[j],x,p)%p,1),0),p)}
  function mult(P,z,p){
    if(!P.length)return Infinity;
    const bs=exps(z.length,degree(P)).sort((a,b)=>sum(a)-sum(b));
    for(const b of bs)if(ev(deriv(P,b,p),z,p))return sum(b);
    throw Error("nonzero Taylor polynomial cannot vanish coefficientwise")
  }
  for(const p of [2,3,5])for(const h of [1,2,3]){
    const gs=grid(p,h),ps=[];
    // Exact equality control: product_i (X_i^p-X_i).
    let sharp=[{e:[],c:1}];
    for(let i=0;i<h;i++)sharp=sharp.flatMap(a=>[{e:[...a.e,p],c:a.c},{e:[...a.e,1],c:mod(-a.c,p)}]);
    ps.push(sharp);
    for(let j=0;j<10;j++){
      const d=1+rand(4),P=exps(h,d).map(e=>({e,c:rand(p)})).filter(a=>a.c);
      if(P.length)ps.push(P);
    }
    for(const P of ps){
      const e=degree(P);let total=0;
      for(const z of gs){const m=mult(P,z,p);total+=m;out.gridSites++;if(m)out.positiveMultiplicities++;
        for(let i=0;i<h;i++){
          const b=Array(h).fill(0);b[i]=1;
          const Q=deriv(P,b,p);if(Q.length){const v=mult(Q,z,p);ok(v>=m-1,"Hasse multiplicity decrease");if(m>1)out.nontrivialDerivativeChecks++;out.derivativeChecks++}
        }
      }
      ok(total<=e*p**(h-1),"multiplicity grid bound");
      if(P===sharp){ok(total===e*p**(h-1),"sharp grid control");out.sharpGridControls++}
      out.polynomials++;
    }
    const q=p**h,r=h+1;
    for(let j=0;j<12;j++){
      const ds=gs.filter(()=>rand(3)!==0);if(!ds.length)ds.push(gs[0]);const M=ds.length,S=new Set();
      for(const v of ds){
        const x=Array.from({length:r},()=>rand(p)),line=new Set();
        for(let a=0;a<p;a++){const z=[...v,1].map((d,i)=>mod(x[i]+a*d,p));line.add(key(z));S.add(key(z))}
        ok(line.size===p,"full line");out.fieldLines++;
      }
      const s=BigInt(S.size),a=BigInt(p*M),b=BigInt(q+M);
      ok(s*b**BigInt(r)>=a**BigInt(r),"density cardinality");
      for(let N=1;N<=15;N++){
        const D=Math.floor((M*N*p-1)/(q+M)),L=Math.ceil(q*N/(q+M));
        ok(D+(p-1)*(L-1)<N*p,"derivative degree threshold");
        ok(L*M>D*p**(h-1),"multiplicity contradiction");
        out.multiplicityThresholds+=2;
        ok(s*binom(N+r-1,r)>=binom(D+r,r),"finite dimension ratio");out.dimensionRatios++;
      }
      // For each direction, exactly M shears cover it.
      const cov=new Map(gs.map(v=>[key(v),0]));
      for(const w of gs)for(const v of ds){const z=key(v.map((x,i)=>mod(x+w[i],p)));cov.set(z,cov.get(z)+1)}
      ok([...cov.values()].every(x=>x===M),"uniform shear coverage");out.shearChecks+=q;
      out.lineFamilies++;
    }
  }
  ok(out.sharpGridControls===9&&out.nontrivialDerivativeChecks>0,"positive controls");
  return out;
}
if(typeof module!=="undefined")module.exports={audit};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
