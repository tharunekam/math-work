/** Exact finite checks for first-discard uniqueness, bandwise normalization,
 * and the factorial estimate. No floating point is used. */
export function verify() {
  const charges = [6,6,6,5,5,5,4,4,4,3,3,3];
  const den = 101n;
  const weights = [2n,3n,7n,5n,11n,3n,2n,13n,3n,7n,17n,2n];
  const allMasks = 1 << charges.length;
  let cuts = 0, partialBands = 0, ranks = 0, subfamilies = 0;
  const product = values => values.reduce((a,b)=>a*b,1n);
  const range = n => Array.from({length:n},(_,i)=>i);
  for (let level=10; level<=40; level++) {
    for (let stop=0; stop<=1; stop++) {
      const reached = new Set();
      const walk = (at,mask,used,cost) => {
        if (at===charges.length) return;
        walk(at+1,mask,used,cost);
        const next = mask | (1<<at), size=used+1, total=cost+charges[at];
        if (size%2!==stop || 5*total+12*charges[at]<=5*level) {
          walk(at+1,next,size,total);
          return;
        }
        if (reached.has(next)) throw Error("duplicate boundary set");
        reached.add(next); cuts++;
        const processed = range(at+1);
        const charge = charges[at];
        const higher = processed.filter(i=>charges[i]>charge);
        const same = range(charges.length).filter(i=>charges[i]===charge);
        const current = processed.filter(i=>charges[i]===charge);
        if (current.length<same.length) partialBands++;
        const s = same.reduce((a,i)=>a+weights[i],0n);
        const currentProd = product(current.map(i=>den-weights[i]));
        if (s>=den || (den-s)*den**BigInt(current.length)>den*currentProd)
          throw Error("a partial band violates its full-band union bound");
        const denominator = product(processed.map(i=>den-weights[i]));
        const hi = product(higher.map(i=>den-weights[i]));
        if (denominator!==hi*currentProd) throw Error("prefix normalization fails");
      };
      walk(0,0,0,0);
      const independent = new Set();
      for (let mask=1; mask<allMasks; mask++) {
        const selected = range(charges.length).filter(i=>(mask>>i)&1);
        let cost=0;
        for (let pos=0; pos<selected.length; pos++) {
          const i=selected[pos]; cost+=charges[i];
          if ((pos+1)%2===stop && 5*cost+12*charges[i]>5*level) {
            if (pos+1===selected.length) independent.add(mask);
            break;
          }
        }
      }
      if (independent.size!==reached.size || [...independent].some(mask=>!reached.has(mask)))
        throw Error("first-discard enumeration differs");
    }
  }
  for (let charge=3; charge<=6; charge++) {
    const band=range(charges.length).filter(i=>charges[i]===charge);
    const sum=band.reduce((n,i)=>n+weights[i],0n);
    for (let k=0;k<=band.length;k++) {
      const family=[];
      for (let mask=0; mask<1<<band.length; mask++) {
        const chosen=band.filter((_,i)=>(mask>>i)&1);
        if (chosen.length===k) family.push(product(chosen.map(i=>weights[i])));
      }
      const factorial=product(range(k).map(i=>BigInt(i+1))); ranks++;
      for(let sub=0;sub<1<<family.length;sub++) {
        const mass=family.reduce((a,w,i)=>a+(((sub>>i)&1)?w:0n),0n);
        if (mass*factorial>sum**BigInt(k)) throw Error("factorial bound violated");
        subfamilies++;
      }
    }
  }
  return {levels:31,parities:2,exhaustive_masks:62*allMasks,first_cuts:cuts,
    partial_band_cuts:partialBands,band_ranks:ranks,ranked_subfamilies:subfamilies};
}

if (typeof process!=="undefined" && process.argv[1]?.endsWith("ordered-fixtures.mjs")) {
  console.log(JSON.stringify(verify()));
}
