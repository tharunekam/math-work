function verifyFourHoleMass(codes) {
  const factorial=n=>{let v=1n;for(let j=2;j<=n;j++)v*=BigInt(j);return v;};
  const ordered=[];
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)for(let d=0;d<4;d++){
    if(new Set([a,b,c,d]).size===4)ordered.push([a,b,c,d]);
  }
  let sum=0n;
  for(const code of codes){
    const labels=[...code].map(x=>parseInt(x,16)),counts=Array(16).fill(0);
    for(const x of labels)counts[x]++;
    const holes=[0,1,2,3].map(k=>labels.map((x,i)=>(x&(1<<k))?1<<i:0).reduce((a,b)=>a|b));
    if(labels.length!==12||holes.some(x=>x.toString(2).replace(/0/g,"").length!==3)||new Set(holes).size!==4)throw Error("Invalid four-hole family");
    let valid=0;
    for(const perm of ordered){
      const transformed=labels.map(x=>perm.reduce((m,k,i)=>m|(((x>>i)&1)<<k),0)).sort((a,b)=>a-b).map(x=>x.toString(16)).join("");
      if(transformed<code)throw Error("Family is not in canonical order");
      if(transformed===code)valid++;
    }
    let denominator=BigInt(valid);
    for(const c of counts)denominator*=factorial(c);
    const numerator=factorial(12);
    if(numerator%denominator)throw Error("Nonintegral orbit");
    sum+=numerator/denominator;
  }
  const total=220n*219n*218n*217n/24n;
  if(new Set(codes).size!==codes.length||sum!==total)throw Error("Incomplete or repeated orbit");
  return {types:codes.length,labelledFamilies:sum.toString(),expectedBinomial:total.toString()};
}
module.exports={verifyFourHoleMass};