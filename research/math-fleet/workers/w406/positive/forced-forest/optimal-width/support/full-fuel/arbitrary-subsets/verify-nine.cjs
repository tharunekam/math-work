"use strict";
function audit(input) {
  function pow(a,d,n) {
    let r=1n;
    for (const bit of BigInt(d).toString(2)) {
      r=r*r%BigInt(n);
      if (bit==="1")r=r*BigInt(a)%BigInt(n);
    }
    return r;
  }
  const certified=new Set();
  let powers=0;
  for (const {n,witness,factors} of input.certs) {
    if (n===2) {
      if (witness!==null||factors.length) throw Error("Invalid base");
      certified.add(2); continue;
    }
    if (!(0<witness&&witness<n)||factors.some(p=>!certified.has(p))
      ||factors.reduce((a,p)=>a*BigInt(p),1n)!==BigInt(n-1)
      ||pow(witness,n-1,n)!==1n||factors.some(p=>pow(witness,(n-1)/p,n)===1n)) {
      throw Error("Invalid Lucas certificate at "+n);
    }
    powers+=factors.length;
    certified.add(n);
  }
  const states=[{p:43,c:2,D:2n**24n,X:[13,19,31,43],word:[]}];
  for (let i=1;i<input.rows.length;i++) {
    const r=input.rows[i], parent=states[r.parent], X=new Set(parent.X);
    if (r.parent>=i||parent.p>=r.prime||r.j>parent.c||!certified.has(r.prime)
      ||r.ordinary.some(p=>!X.delete(p))
      ||2n**BigInt(r.k)*3n**BigInt(r.j)*r.ordinary.reduce((a,p)=>a*BigInt(p),1n)!==BigInt(r.prime+1)) {
      throw Error("Invalid edge "+i);
    }
    X.add(r.prime);
    const c=parent.c-r.j,D=parent.D*2n**BigInt(r.k);
    const twiceK=6n*3n**BigInt(c)*[...X].reduce((a,p)=>a*BigInt(p),1n);
    if(D>=twiceK)throw Error("Reached terminal inequality at "+i);
    states.push({p:r.prime,c,D,X:[...X].sort((x,y)=>x-y),word:[...parent.word,r.prime]});
  }
  const leaves=input.ends.map(i=>states[i]);
  for (const [i,leaf] of leaves.entries()) {
    if(leaf.c||leaf.p!==input.ceiling||leaf.word.length!==46||JSON.stringify(leaf.word)!==JSON.stringify(input.words[i])) {
      throw Error("Invalid final state "+i);
    }
  }
  return {primes:certified.size,properLucasChecks:powers,nonrootEdges:states.length-1,nonterminalPositions:states.length,
    distinctFinalSupports:new Set(leaves.map(a=>a.X.join(","))).size,distinctWords:new Set(leaves.map(a=>a.word.join(","))).size,
    largestPrime:input.ceiling};
}
const source=require("./nine-histories.json");
process.stdout.write(JSON.stringify(audit(source),null,2)+"\n");
