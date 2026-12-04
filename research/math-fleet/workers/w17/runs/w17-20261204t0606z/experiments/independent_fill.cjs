/* Exact rational independent-set fill experiments. Not a universal proof.
 * Each I is a maximal independent set; J is an independent disjoint fill set.
 * Ordering J by weighted degree into I solves its linear fill problem exactly.
 * All arithmetic used in inequalities is BigInt. Energies use denominator D^2.
 */
"use strict";
function independentFillExact(nums, restrictBase) {
  const nb=[2360,2416,2528,4801,4739,4615,9230,9244,25095,34104,19136,37895,26680,37312,38144,27136];
  if(nums.length!==16)throw Error("sixteen numerators required");
  const w=nums.map(BigInt),D=w.reduce((s,n)=>s+n,0n);
  if(D<=0n||w.some(n=>n<0n))throw Error("nonnegative, nonzero weights required");
  const ind=Array(65536).fill(false),mass=Array(65536).fill(0n);ind[0]=true;
  for(let m=1;m<65536;m++){const b=m&-m,i=31-Math.clz32(b),r=m^b;ind[m]=ind[r]&&!(r&nb[i]);mass[m]=mass[r]+w[i];}
  const all=[];for(let m=0;m<65536;m++)if(ind[m])all.push(m);
  const maximal=all.filter(m=>!nb.some((_,i)=>!(m&(1<<i))&&ind[m|(1<<i)]));
  let best=null,bottle=null,familyCount=0,feasibleCount=0;
  for(const I of maximal){
    if(restrictBase!==undefined&&I!==restrictBase)continue;
    const raw=[...new Set(maximal.map(J=>J&~I))];
    const family=raw.filter(J=>!raw.some(K=>K!==J&&(J&K)===J));
    familyCount+=family.length;
    if(2n*mass[I]>=D)return {independent_sets:all.length,maximal_independent_sets:maximal.length,energy_denominator:(D*D).toString(),min_family_numerator:"0",independent_half_support:I,scope:"finite rational input only"};
    const need=D-2n*mass[I];
    const deg=nb.map(N=>mass[N&I]);
    for(const J of family){
      if(2n*mass[J]<need)continue;feasibleCount++;
      const order=nb.map((_,i)=>i).filter(i=>J&(1<<i)).sort((i,j)=>deg[i]<deg[j]?-1:deg[i]>deg[j]?1:i-j);
      let r=need,q=0n,last=0n,mask=I,pivot=-1,residual=0n;
      for(const j of order){
        const take=r<2n*w[j]?r:2n*w[j];
        q+=take*deg[j];r-=take;
        if(take>0n)last=deg[j];
        if(take===2n*w[j])mask|=1<<j;else {pivot=j;residual=take;}
        if(r===0n)break;
      }
      if(r!==0n)throw Error("capacity calculation failed");
      if(pivot<0)pivot=nb.findIndex((_,j)=>!(mask&(1<<j)));
      const candidate={numerator:q.toString(),baseI:I,J,mask,pivot,residual_over_2D:residual.toString()};
      if(best===null||q<BigInt(best.numerator))best=candidate;
      const b=need*last;
      if(bottle===null||b<BigInt(bottle.numerator))bottle={numerator:b.toString(),baseI:I,J,last_degree:last.toString()};
    }
  }
  return {numerators:w.map(String),denominator:D.toString(),energy_denominator:(D*D).toString(),independent_sets:all.length,maximal_independent_sets:maximal.length,family_count:familyCount,feasible_fills:feasibleCount,best_greedy:best,best_bottleneck:bottle,greedy_meets_threshold:best!==null&&25n*BigInt(best.numerator)<=D*D,bottleneck_meets_threshold:bottle!==null&&25n*BigInt(bottle.numerator)<=D*D,scope:"finite rational input only"};
}
if (typeof module !== "undefined") module.exports={independentFillExact};
if (typeof require !== "undefined" && require.main===module) {
  const nums=process.argv[2]?JSON.parse(process.argv[2]):[1,3,3,3,3,1,3,3,7,7,6,7,7,6,1,1];
  const base=process.argv[3]===undefined?undefined:Number(process.argv[3]);
  process.stdout.write(JSON.stringify(independentFillExact(nums,base),null,2)+"\n");
}
