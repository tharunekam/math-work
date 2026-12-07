"use strict";
function must(ok,msg){if(!ok)throw Error(msg);}
function row(p){
  const b=4*p;
  return Array.from({length:p},(_,t)=>b*b*t+b*((t*t)%p)+((t*t*t)%p));
}
function b3(a){
  let n=0;const sums=new Set();
  for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){
    n++;sums.add(a[i]+a[j]+a[k]);
  }
  return sums.size===n;
}
function runOne(p){
  const x=row(p),n=x.length,D=21,span=x[n-1]-x[0];
  must(b3(x)&&span<=D*n**3,"finite moment donor");
  const gaps=new Set(),strict=[],all=[];
  for(let i=0;i<n;i++)for(let j=i;j<n;j++){
    const sum=x[i]+x[j];all.push(sum);
    if(i<j){gaps.add(x[j]-x[i]);strict.push({sum,mask:(1n<<BigInt(i))|(1n<<BigInt(j))});}
  }
  all.sort((a,b)=>a-b);
  const minGap=Math.min(...all.slice(1).map((v,i)=>v-all[i]));
  must(minGap>2*n,"sharpness barrier");
  strict.sort((a,b)=>a.sum-b.sum);
  const repr=new Map();
  for(let i=0;i<strict.length;i++)for(let j=0;j<i;j++){
    const d=strict[i].sum-strict[j].sum,up=strict[i].mask,down=strict[j].mask;
    if(p>=41&&d%p!==0)continue;
    const t=repr.get(d)||{records:0,matching:0,used:0n,positive:0n,negative:0n};
    t.records++;
    if(gaps.has(d)){must((up&down)!==0n,"native strict disjoint witness");}
    else{
      must((up&down)===0n&&(up&t.positive)===0n&&(down&t.negative)===0n,"proper role uniqueness");
      t.positive|=up;t.negative|=down;
      if((t.used&(up|down))===0n){t.used|=up|down;t.matching++;}
    }
    repr.set(d,t);
  }
  for(const [d,t] of repr){
    if(gaps.has(d))must(t.records<=n,"native cap");
    else must(2*t.records<=n&&5*t.matching>=t.records,"nonnative cap/matching");
  }
  const results=[];
  for(const s of (p>=41?[p]:[1,2,3,5]))for(const h of [...new Set([36*D*n+1,Math.floor(D*n**3/s)])]){
    if(h<36*D*n||h*s>D*n**3)continue;
    let native=0,pop=0,mass=0;
    for(let k=1;k<h;k++){
      const d=k*s,t=repr.get(d);
      if(gaps.has(d))native++;
      if(t){
        mass+=t.records;
        if(!gaps.has(d)&&384*D*t.records>=n&&1920*D*t.matching>=n)pop++;
      }
    }
    must(144*D*mass>=n*h,"group lower bound");
    if(576*D*native<=h)must(384*D*pop>=h,"popular forbidden fraction");
    results.push({s,h,native,pop,mass,secondCertified:576*D*native<=h});
  }
  return {p,sites:n,span,minPairSumGap:minGap,enumeratedDefectStep:p>=41?p:1,positiveDefects:repr.size,progressions:results};
}
function run(){const rows=[7,11,17,23,31,41,47,53].map(runOne);
  must(rows.some(r=>r.progressions.some(z=>z.secondCertified&&z.pop>0)),"genuine nonnative branch");
  return {rows,eligible:rows.reduce((v,r)=>v+r.progressions.length,0),
    second:rows.reduce((v,r)=>v+r.progressions.filter(z=>z.secondCertified).length,0)};
}
console.log(JSON.stringify(run(),null,2));
