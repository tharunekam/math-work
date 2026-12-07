/** Independent exact replay of the positive Rosser transfer through constant-charge bands. */
export function compareTransfers() {
  const den=101n, bands=[
    {charge:6,weights:[2n,3n,7n]}, {charge:5,weights:[5n,11n,3n]},
    {charge:4,weights:[2n,13n,3n]}, {charge:3,weights:[7n,17n,2n]}
  ];
  const flat=bands.flatMap(b=>b.weights.map(w=>[b.charge,w]));
  const powers=Array.from({length:flat.length+1},(_,k)=>den**BigInt(k));
  const moments=bands.map(({weights})=>{
    let e=[1n];
    for(const w of weights){
      const next=[...e,0n];
      for(let k=0;k<e.length;k++)next[k+1]+=w*e[k];
      e=next;
    }
    return e;
  });
  let cases=0, retained=0, exactTotal=0n;
  for(let level=10;level<=40;level++) for(const stop of [0,1]) {
    const hits=(parity,cost,charge)=>parity===stop && 5*cost+12*charge>5*level;
    const finish=(parity,cost)=>BigInt((cost+1)**2+17*parity);
    function direct(i,parity,cost) {
      if(i===flat.length)return finish(parity,cost);
      const [c,w]=flat[i],skip=den*direct(i+1,parity,cost);
      return skip + (hits(1-parity,cost+c,c)?0n:w*direct(i+1,1-parity,cost+c));
    }
    function grouped(i,parity,cost) {
      if(i===bands.length)return finish(parity,cost);
      const {charge,weights}=bands[i];let total=0n;
      for(let k=0;k<=weights.length;k++){
        const next=(parity+k)%2, newCost=cost+k*charge;
        if(k && hits(next,newCost,charge))break;
        total+=moments[i][k]*powers[weights.length-k]*grouped(i+1,next,newCost);
      }
      return total;
    }
    for(const initial of [0,1]) for(const base of [0,7,18]){
      let brute=0n;
      for(let mask=0;mask<2**flat.length;mask++){
        let p=initial, c=base, w=1n, k=0, valid=true;
        for(let at=0;at<flat.length;at++)if((mask>>at)&1){
          const [charge,weight]=flat[at];p=1-p;c+=charge;
          if(hits(p,c,charge)){valid=false;break}
          w*=weight;k++;
        }
        if(valid){brute+=w*powers[flat.length-k]*finish(p,c);retained++}
      }
      const one=direct(0,initial,base), four=grouped(0,initial,base);
      if(one!==brute||four!==brute)throw Error("transfer comparison failed");
      exactTotal+=brute; cases++;
    }
  }
  return {state_tests:cases,labeled_subsets:cases*2**flat.length,
    surviving_terms:retained,direct_enumeration_four_band_total:exactTotal.toString(),
    common_denominator:powers[flat.length].toString()};
}
if (typeof process!=="undefined" && process.argv[1]?.endsWith("transfer-fixtures.mjs"))
  console.log(JSON.stringify(compareTransfers()));
