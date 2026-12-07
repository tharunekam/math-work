"use strict";
// Read the word from right to left. Adding d immediately creates one inversion
// with each still unused h>d, of weight h-d. The other pairs are unchanged.
function inversionHistogram(n,cap,predicate){
  const N=n-1,limit=Math.floor(cap/2),full=2**N-1;
  let data=new Map([[0,new Map([[0,1n]])]]);
  for(let k=N;k>0;k--){
    const next=new Map();
    for(const [used,poly] of data){
      let extra=0,count=0;
      for(let d=N;d>=1;d--){
        const bit=2**(d-1);
        if((used&bit)===0){
          if(!predicate||predicate(k,d)){
            const newMask=used+bit;let target=next.get(newMask);
            for(const [energy,ways] of poly)if(energy+extra<=limit){
              if(!target){target=new Map();next.set(newMask,target);}
              const j=energy+extra;target.set(j,(target.get(j)||0n)+ways);
            }
          }
          count++;
        }
        extra+=count;
      }
    }
    data=next;
  }
  const p=data.get(full)||new Map();
  return Array.from({length:limit+1},(_,i)=>String(p.get(i)||0n));
}
function brute(n,cap){
  const a=Array.from({length:n-1},(_,i)=>i+1),out=Array(Math.floor(cap/2)+1).fill(0n);
  function visit(k){
    if(k===a.length){
      const E=a.reduce((s,v,i)=>s+(v-i-1)**2,0);
      if(E<=cap)out[E/2]++;
      return;
    }
    for(let j=k;j<a.length;j++){[a[j],a[k]]=[a[k],a[j]];visit(k+1);[a[j],a[k]]=[a[k],a[j]];}
  }
  visit(0);return out.map(String);
}
module.exports={inversionHistogram,brute};
if(require.main===module){
 const {countEnergies}=require("./energy-histogram");
 for(let n=2;n<=9;n++){
   const cap=2*Math.ceil(((n-1)**3-(n-1))/6);
   const exact=brute(n,cap);
   if(String(exact)!==String(inversionHistogram(n,cap))||String(exact)!==String(countEnergies(n,cap).counts))throw Error("small coefficient mismatch");
 }
 const r=countEnergies(31,174);
 if(String(r.counts)!==String(inversionHistogram(31,174)))throw Error("order 31 disagreement");
 console.log(JSON.stringify(r));
}
