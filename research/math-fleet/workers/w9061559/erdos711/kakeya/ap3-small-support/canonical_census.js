"use strict";

// Hyperplanes 2*x[j] = x[i]+x[k] in the strict positive gap cone.
// Canonical augmentation visits each relatively open flat once. Each child
// keeps the minimal-support rays after exact intersection with one hyperplane.
function exactThreeAP(s, firstBranch=null) {
  const d=s-1, triples=[];
  for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)for(let k=j+1;k<s;k++)triples.push([i,j,k]);
  const stats=Array(d).fill(0), scoreHist={}, witness={}; let largest=1,finalSkipped=0;
  function gcd(a,b){while(b){const next=a%b;a=b;b=next}return a}
  function positiveRay(r, key){
    let h=0, mask=0;
    for(let t=0;t<d;t++){
      if(!Number.isSafeInteger(r[t]) || r[t]<0)throw Error("nonexact ray");
      largest=Math.max(largest,r[t]);
      if(r[t]) {h=gcd(h,r[t]);mask|=1<<t;}
    }
    if(!h)throw Error("zero ray");
    if(h>1)for(let t=0;t<d;t++)r[t]/=h;
    if(!key.has(mask))key.set(mask,r);
  }
  function visit(R,begin,parentForced,chosen,depth) {
    const x=R.map(r=>{let y=0;return [0,...r.map(t=>y+=t)]});
    const signs=[],forced=[];
    for(let ti=0;ti<triples.length;ti++){
      const [i,j,k]=triples[ti],sig=x.map(a=>2*a[j]-a[i]-a[k]);
      signs.push(sig);
      const f=sig.every(t=>t===0); forced.push(f);
      if(ti<chosen && f && !parentForced[ti]){finalSkipped++;return;}
    }
    stats[depth]++;
    const directions=new Set();
    for(let h=0;h<triples.length;h++)if(forced[h]){
      const [i,j]=triples[h];
      directions.add(x.map(a=>a[j]-a[i]).join(","));
    }
    const score=directions.size;
    scoreHist[score]=(scoreHist[score]||0)+1;
    if(!witness[score])witness[score]=R;
    for(let t=begin;t<triples.length;t++) {
      if(depth===0&&firstBranch!==null&&t!==firstBranch)continue;
      const z=signs[t],pos=[],neg=[],key=new Map();
      for(let u=0;u<R.length;u++){if(z[u]>0)pos.push(u);else if(z[u]<0)neg.push(u);}
      if(!pos.length||!neg.length)continue;
      for(let u=0;u<R.length;u++)if(z[u]===0)positiveRay(R[u].slice(),key);
      for(const i of pos)for(const j of neg)
        positiveRay(R[i].map((val,k)=>z[i]*R[j][k]-z[j]*val),key);
      const masks=[...key.keys()], rays=masks.filter(m=>!masks.some(k=>k!==m&&(k&m)===k)).map(m=>key.get(m));
      if(!rays.length)throw Error("empty intersection");
      visit(rays,t+1,forced,t,depth+1);
    }
  }
  visit(Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>Number(i===j))),0,[],-1,0);
  return {sites:s,flatsByCodimension:stats,histogram:scoreHist,max:Math.max(...Object.keys(scoreHist).map(Number)),largestIntermediate:largest,canonicalSkips:finalSkipped};
}

function fullCensus(n) {
  return exactThreeAP(n);
}
if (require.main === module) {
  const n = Number(process.argv[2] || 9);
  if (!Number.isInteger(n) || n < 2 || n > 9) throw Error("Use a site count 2 through 9");
  process.stdout.write(JSON.stringify(fullCensus(n), null, 2) + "\n");
}
module.exports = { exactThreeAP };
