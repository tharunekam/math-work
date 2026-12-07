"use strict";
const {fullOrientationScenarios}=require("./replay-orientations.js");
function pairSensitivity(c) {
  return Object.fromEntries(c.pair.map(s=>{
    const W=63^s;
    const lower=[0,1].map(h=>{
      let bound=c.grid[h][W];
      for(const t of [...c.pair,...c.higher]){
        if((t&W)===t)bound-=Math.max(...c.points[t].map(v=>v[h]))*c.grid[h][W^t];
      }
      if(bound<=0||!Number.isSafeInteger(bound))throw Error("Complement bound failed");
      return bound;
    });
    return [c.supports[s].join(","),Math.min(...lower)];
  }));
}

function lossesForPhase(scenario,full,free,index) {
  let values=[[]];const choices=[[0],[1],[2],[1,2]];
  full.qs.forEach((q,i)=>{
    if(!free.includes(q))values=values.flatMap(v=>choices[scenario.states[i][index]].map(t=>[...v,t]));
  });
  return values.map(v=>v.join(","));
}

function solveCoupled(data,C,primes,p,U,free,k,build,minimum) {
  const all=fullOrientationScenarios(U,p,C),table=new Map(),pairs=new Map();
  const supportRows={};
  for(const z of primes){
    if(!z.support.every(q=>U.includes(q)))continue;
    const q=z.support.join(","), mask=z.support.reduce((v,q,i)=>v+(free.includes(q)?1<<i:0),0);
    const found=z.masks.find(v=>v.mask===mask);
    if(!found)throw Error("Missing pair mask");
    const byPhase=(supportRows[q]??=[0,0,0]);
    for(const f of found.pairs)byPhase[f.j]+=f.deficit;
  }
  function caseOf(j,key){
    const tag=[j,key].join("|");if(table.has(tag))return table.get(tag);
    const loss=key?key.split(",").map(Number):[];
    const c=build(data,p,U,free,loss,j), shape=JSON.stringify([Array.from(c.grid[0]),Array.from(c.grid[1]),c.points]);
    if(!pairs.has(shape))pairs.set(shape,minimum(c,k));
    const res={...pairs.get(shape),sensitivity:pairSensitivity(c)};
    table.set(tag,res);return res;
  }
  const values=new Map();let low=null,covered=0;
  const fractionGt=(n,d,m,e)=>BigInt(n)*BigInt(e)>BigInt(m)*BigInt(d);
  const failures=[];
  for(let i=0;i<all.rows.length;i++){
    const sc=all.rows[i], [j,t]=sc.phases;
    let best=null;
    for(const a of lossesForPhase(sc,all,free,0))for(const b of lossesForPhase(sc,all,free,1)){
      const key=[j,a,b].join("|");let bound=values.get(key);
      if(!bound){
        const x=caseOf(j,a),y=caseOf(t,b);
        let bonus=0;
        for(const [s,def] of Object.entries(supportRows))bonus+=def[j]*Math.min(x.sensitivity[s],y.sensitivity[s]);
        const den=x.N+y.N,n=Math.max(x.survive,y.survive,x.survive+y.survive+bonus);
        if(!Number.isSafeInteger(den)||!Number.isSafeInteger(n))throw Error("Paired bound exceeds exact integer range");
        bound={n,den,bonus,individual:[x.survive,y.survive]};
        values.set(key,bound);
      }
      if(!best||fractionGt(bound.n,bound.den,best.n,best.den))best=bound;
    }
    if(best.n>0)covered++;else failures.push(i);
    if(!low||fractionGt(low.n,low.den,best.n,best.den))low=best;
  }
  return {parity:p,U,free,budget:k,covered,total:all.rows.length,worst:low,uncovered:failures,objective_values:Object.fromEntries(values)};
}
module.exports={solveCoupled};
