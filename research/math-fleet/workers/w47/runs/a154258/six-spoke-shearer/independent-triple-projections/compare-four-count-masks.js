"use strict";

const fs=require("node:fs");
const path=require("node:path");
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));

function compareFour(exact, ordinary, coupled, at) {
  const directions = [];
  function gcd(a,b) { return b ? gcd(b,a%b) : a; }
  for (let a=0; a<=3; a++) for (let b=0; b<=3; b++)
    for (let c=0; c<=3; c++) for (let d=0; d<=3; d++) {
      if (gcd(gcd(a,b),gcd(c,d))===1) directions.push([a,b,c,d]);
    }
  function bestWithinCap(pairs, cap, u, v) {
    let best=0;
    for (const point of pairs) {
      const [a,b]=point;
      if (u>=v) {
        const x=Math.min(a,cap);
        best=Math.max(best,u*x+v*Math.min(b,cap-x));
      } else {
        const y=Math.min(b,cap);
        best=Math.max(best,v*y+u*Math.min(a,cap-y));
      }
    }
    return best;
  }
  const reports=[];
  for (let idx=0; idx<exact.results.length; idx++) {
    const {phases,frontier}=exact.results[idx], [j,k]=phases;
    const pairsJ=ordinary.phases[j][at][1], pairsK=ordinary.phases[k][at][1];
    const sums=coupled.masks[at].pair_frontiers[idx].points;
    const reductions=[];
    for (const w of directions) {
      const old=Math.max(...sums.map(([s,t])=>
        bestWithinCap(pairsJ,s,w[0],w[1])+bestWithinCap(pairsK,t,w[2],w[3])));
      const energy=q=>w.reduce((s,v,i)=>s+v*q[i],0);
      let best=0, witness=-1;
      for (const q of frontier) {
        const v=energy(q);if(v>best || witness<0){best=v;witness=q[4]}
      }
      if(old<best) throw Error("Invalid relaxation");
      if(old>best)reductions.push({weights:w,separate_frontiers:old,exact:best,residue:witness});
    }
    reports.push({phases,directions:directions.length,strict:reductions.length,reductions});
  }
  return {prime:exact.prime,reports};
}

const ordinary=read("seven-joint-frontiers.json"),coupled=read("seven-common-residue-frontiers.json");
const stored=read("four-count-masks-weighted-comparison.json");
let total=0,strict=0,points=0;
for(let i=0;i<ordinary.length;i++){
  const p=ordinary[i].prime, all=read("four-count-masks-"+p+".json");
  for(let k=0;k<7;k++){
    const exact={prime:p,results:all.masks[k].results};
    const report=compareFour(exact,ordinary[i],coupled[i],k);
    for(let j=0;j<3;j++){
      const g=report.reports[j], expectation=stored.primes[i].rows[3*k+j];
      const largest=g.reductions.reduce((a,b)=>!a||b.separate_frontiers-b.exact>a.separate_frontiers-a.exact?b:a,null);
      if(expectation.strict!==g.strict||JSON.stringify(largest)!==JSON.stringify(expectation.largest_gain))throw Error("Weighted comparison mismatch");
      total+=g.directions;strict+=g.strict;points+=exact.results[j].frontier.length;
    }
  }
}
if(total!==stored.total||strict!==stored.strict||points!==stored.points)throw Error("Aggregate mismatch");
process.stdout.write(JSON.stringify({total,strict,points})+"\n");
