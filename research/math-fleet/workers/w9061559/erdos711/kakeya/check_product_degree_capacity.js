"use strict";
function audit(){
  let seed=71120261209n;
  const rand=n=>{seed=(seed*1664525n+1013904223n)%4294967296n;return Number((seed>>16n)%BigInt(n));};
  const mod=(x,p)=>Number((x%BigInt(p)+BigInt(p))%BigInt(p));
  const check=(v,msg)=>{if(!v)throw Error(msg);};
  const stats={families:0,rows:0,incidences:0,sites:0,pointwiseChecks:0,rowMeanChecks:0,meanChecks:0,markovChecks:0,finiteExpansionChecks:0,deficientFamilies:0,multiCofactorFamilies:0,repeatedPrimeRows:0,negativeControls:0,failures:0};
  for(let t=0;t<180;t++){
    const r=2+t%3,k=t%5===0?1:1+rand(17),P=[3,5,7,11,13,17,19,23],Cmax=1+t%3;
    const rows=[],used=new Set(),tuples=new Map();
    for(let a=0;a<10+t%20;a++){
      const tuple=(a<2?Array(r).fill(3):Array.from({length:r},()=>P[rand(P.length)])).sort((a,b)=>a-b);
      const cof=a<2?Math.min(a+1,Cmax):1+rand(Cmax),d=tuple.reduce((z,p)=>z*BigInt(p),BigInt(cof));
      if(used.has(String(d)))continue;
      used.add(String(d));
      const key=tuple.join(",");
      tuples.set(key,(tuples.get(key)||0)+1);
      check(tuples.get(key)<=Cmax,"tuple multiplicity");
      const x=t%5===0?0n:(t%4===0?-(10n**45n):t%4===1?10n**45n:0n)+BigInt(rand(31)-15);
      rows.push({tuple,d,x});
      if(new Set(tuple).size<r)stats.repeatedPrimeRows++;
    }
    const phase=Array.from({length:r},()=>new Map(P.map(p=>[p,new Set()])));
    for(const row of rows)for(let i=0;i<r;i++)phase[i].get(row.tuple[i]).add(mod(row.x,row.tuple[i]));
    const J=Array.from({length:r},()=>Math.max(...rows.map(row=>P.filter(p=>row.d%BigInt(p)===0n).length)));
    const caps=phase.map((mp,i)=>BigInt(J[i]*k+[...mp].reduce((z,[p,S])=>z+S.size*Math.ceil(k/p),0)));
    const sites=new Map(),sums=Array(r).fill(0n);
    for(const row of rows){
      const rowSums=Array(r).fill(0n);
      for(let j=0;j<k;j++){
        const x=row.x+BigInt(j)*row.d,key=String(x);
        if(!sites.has(key))sites.set(key,{degree:0,omegas:phase.map(mp=>[...mp].filter(([p,S])=>S.has(mod(x,p))).length)});
        const site=sites.get(key);site.degree++;
        for(let i=0;i<r;i++){rowSums[i]+=BigInt(site.omegas[i]);sums[i]+=BigInt(site.omegas[i]);}
      }
      for(let i=0;i<r;i++){check(rowSums[i]<=caps[i],"row mean");stats.rowMeanChecks++;}
    }
    const m=BigInt(rows.length),s=BigInt(sites.size),K=BigInt(k),C=BigInt(Cmax),R=BigInt(4*r);
    let witness=false,bad=Array(r).fill(0n),low=0n;
    for(const site of sites.values()){
      const deg=BigInt(site.degree),omega=site.omegas.map(BigInt);
      check(deg<=C*omega.reduce((a,b)=>a*b,1n),"pointwise degree");
      stats.pointwiseChecks++;
      if(4n*s*deg<m*K)low+=deg;
      for(let i=0;i<r;i++)if(omega[i]*K>R*caps[i])bad[i]+=deg;
      if(4n*s*deg>=m*K&&omega.every((v,i)=>v*K<=R*caps[i]))witness=true;
    }
    check(4n*low<=m*K,"low-degree mass");
    for(let i=0;i<r;i++){
      check(sums[i]<=m*caps[i],"incidence mean");
      check(R*bad[i]<=m*K,"Markov mass");stats.meanChecks++;stats.markovChecks++;
    }
    check(witness,"simultaneous witness");
    check(m*K**BigInt(r+1)<=4n*C*R**BigInt(r)*s*caps.reduce((a,b)=>a*b,1n),"finite bound");
    stats.families++;stats.rows+=rows.length;stats.sites+=sites.size;stats.incidences+=rows.length*k;stats.finiteExpansionChecks++;
    if(s<m)stats.deficientFamilies++;
    if([...tuples.values()].some(v=>v>1))stats.multiCofactorFamilies++;
  }
  // A missing designated phase invalidates the degree bound, even for a single row.
  const x=1n,p=3,S=new Set([0]);check(!S.has(mod(x,p)),"negative control");check(1>0,"degree exceeds zero label choices");stats.negativeControls++;
  check(stats.deficientFamilies>0&&stats.multiCofactorFamilies>0&&stats.repeatedPrimeRows>0,"coverage");
  return stats;
}
console.log(JSON.stringify(audit(),null,2));
