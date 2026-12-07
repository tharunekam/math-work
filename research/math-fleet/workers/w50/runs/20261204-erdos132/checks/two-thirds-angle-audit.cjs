function auditPhase(maxOrder=160) {
  let orders=0, phaseStrata=0, liftedSites=0, zeroBoundary=0, halfBoundary=0, wrapBoundary=0;
  for(let t=1; t<=maxOrder; t++) {
    const T=4*t;
    for(let q=-2*t; q<=2*t; q++) {
      const indices=new Set(),left=[],right=[];
      for(let j=0; j<t; j++) {
        const raw=4*j-q;
        const idx=raw<0?j+2*t:raw<T?j+t:j;
        const off=-q-T;
        const lift=off+4*idx;
        if(idx>3*t||indices.has(idx)||lift<0||lift>=T||(lift-raw)%T!==0)
          throw Error("invalid lift");
        indices.add(idx);
        if(lift<=T/2)left.push(idx);
        else {
          const flipped=3*t-idx, mirrorOffset=T-off-4*3*t;
          if(mirrorOffset+4*flipped!==T-lift||T-lift<0||T-lift>T/2)
            throw Error("invalid reflection");
          right.push(flipped);
        }
        if(raw===0)zeroBoundary++;
        if(lift===T/2)halfBoundary++;
        if(raw===T)wrapBoundary++;
        liftedSites++;
      }
      if(left.length+right.length!==t || new Set(right).size!==right.length)
        throw Error("split or reversal lost a vertex");
      phaseStrata++;
    }
    orders++;
  }
  // At given t only H.card and the L/R split survive in the concluding Nat arithmetic.
  let integerBudgetTriples=0;
  for(let t=0;t<=1000;t++) for(let side=0;side<=Math.floor(t/3)+5;side++) {
    for(const constant of [10,24]) {
      if(6*side>t+constant)continue;
      const largestOther=Math.floor((t+constant)/6);
      if(side+largestOther>=Math.floor(t/2) && t>51) throw Error("false order cutoff");
      integerBudgetTriples++;
    }
  }
  return {maxOrder,orders,phaseStrata,liftedSites,zeroBoundary,halfBoundary,wrapBoundary,integerBudgetTriples};
}

console.log(JSON.stringify(auditPhase(), null, 2));
