/** A second dynamic program evaluates each real factorial polynomial by Horner's
 * rule. Rounding inside the nested expression is independent of coefficient rounding. */
export function horner(level=1229, highest=511, lowest=3,bits=96) {
  const Q=1n<<BigInt(bits), ceil=(n,d)=>(n+d-1n)/d;
  let previous=[Array(level+1).fill(0n),Array(level+1).fill(0n)];
  let nested=0,states=0,maxRank=0;const checkpoints=[];
  for(let j=lowest;j<=highest;j++) {
    const charge=j+1, denominator=BigInt(125*j);
    if(denominator<=139n)throw Error("nonpositive band complement");
    const rows=[[],[]];
    for(let parity=0;parity<2;parity++)for(let cost=0;cost<=level;cost++) {
      const threshold=5*level-12*charge-5*cost;
      let rank=Math.max(1,Math.floor(threshold/(5*charge))+1);
      rank+=(parity+rank)%2;
      if(rank<1||(parity+rank)%2||5*(cost+rank*charge)+12*charge<=5*level||
        (rank>2 && 5*(cost+(rank-2)*charge)+12*charge>5*level))throw Error("wrong first cut");
      let value=Q;maxRank=Math.max(maxRank,rank);
      for(let k=rank-1;k>=0;k--){
        value=previous[(parity+k)%2][Math.min(level,cost+k*charge)]+
          ceil(139n*value,denominator*BigInt(k+1));nested++;
      }
      rows[parity].push(ceil(value*denominator,denominator-139n));states++;
    }
    previous=rows;
    if(j===lowest||j===highest||j%32===0)
      checkpoints.push([j,rows[0][0].toString(),rows[1][0].toString(),rows[0][level].toString(),rows[1][level].toString()]);
  }
  const lo=previous[0][0],hi=previous[1][0],margin=32n*(Q-lo)-(Q+hi);
  return {level,highest,lowest,bits,states,nested_steps:nested,max_rank:maxRank,
    lower:lo.toString(),upper:hi.toString(),mixed_numerator:margin.toString(),checkpoints};
}
if(typeof process!=="undefined" && process.argv[1]?.endsWith("backward-horner.mjs"))
  console.log(JSON.stringify(horner()));
