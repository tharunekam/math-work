"use strict";
const {energyOracle}=require("./energy-score");
const {assign,energyDual}=require("./energy-dual");
function verify(){
  let assignmentChecks=0,oracleChecks=0,enumerated=0,parityChecks=0,dualChecks=0;const failures=[];
  for(let n=2;n<=9;n++){
    const N=n-1,full=Array.from({length:N},(_,i)=>i+1);
    const prices=Array.from({length:n},(_,d)=>Array.from({length:n},(_,v)=>((23*d*v+13*v*v-11*d*d+47)%67)-28));
    const words=[];
    function generate(p,free){
      if(free.length){for(const d of free)generate([...p,d],free.filter(i=>i!==d));return;}
      const E=p.reduce((s,d,i)=>s+(d-i-1)**2,0),C=p.reduce((s,d,i)=>s+prices[d][i+1],11);
      words.push({p,E,C});enumerated++;if(E%2)throw Error("odd permutation energy");parityChecks++;
    }
    generate([],full);
    const m=full.map(d=>full.map(v=>prices[d][v])),p=assign(m);
    const raw=p.words.reduce((s,j,i)=>s+m[i][j],0);
    if(raw+11!==Math.min(...words.map(w=>w.C)))throw Error("unrestricted minimum");
    assignmentChecks++;
    const prefixes=[[],...[...Array(Math.min(3,N))].map((_,i)=>[i+1]),...words.filter((_,i)=>i%Math.max(1,Math.floor(words.length/7))===0).map(w=>w.p.slice(0,Math.min(4,N)))];
    for(const B of [0,1,2,7,12,23,42]){
      const oracle=energyOracle(n,B,prices,11);
      for(const prefix of prefixes){
        const good=words.filter(w=>w.E<=B&&prefix.every((v,i)=>w.p[i]===v));
        const target=good.reduce((s,w)=>Math.min(s,w.C),Infinity);
        if(oracle.lower(prefix)!==target)throw Error("constrained minimum");
        const r=energyDual(prefix,n,prices,11,B);
        if(r.value>target)throw Error("invalid constrained dual");
        oracleChecks++;dualChecks++;
      }
    }
  }
  return {orders:[2,9],enumerated,parityChecks,assignmentChecks,oracleChecks,dualChecks,failures};
}
module.exports={verify};
if(require.main===module)console.log(JSON.stringify(verify()));
