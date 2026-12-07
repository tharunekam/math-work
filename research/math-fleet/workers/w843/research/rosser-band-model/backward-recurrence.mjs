/** Backward positive Rosser recurrence. Every division is rounded upward.
 * Cost above the level has the same gate outcomes as cost at the level. */
export function backwards(level=1229, highest=511, lowest=3, bits=96) {
  const Q=1n<<BigInt(bits),ceil=(n,d)=>(n+d-1n)/d,size=2*(level+1);
  let table=Array(size).fill(0n),states=0,terms=0,first=0;
  const checkpoints=[];
  for(let j=lowest;j<=highest;j++) {
    const den=BigInt(125*j),charge=j+1;
    if(den<=139n)throw Error("invalid positive inverse density");
    const coeff=[Q];
    for(let k=1;k<=Math.floor(level/charge)+4;k++)
      coeff.push(ceil(coeff[k-1]*139n,den*BigInt(k)));
    const row=Array(size);
    for(let cost=0;cost<=level;cost++)for(let parity=0;parity<2;parity++){
      let sum=table[2*cost+parity],closed=false;
      for(let k=1;k<coeff.length;k++) {
        const total=cost+k*charge,next=(parity+k)%2;
        if(next===0 && 5*total+12*charge>5*level){
          sum+=coeff[k]; first++; closed=true; break;
        }
        sum+=ceil(coeff[k]*table[2*Math.min(total,level)+next],Q);terms++;
      }
      if(!closed)throw Error("unfinished first-discard sequence");
      row[2*cost+parity]=ceil(sum*den,den-139n); states++;
    }
    table=row;
    if(j===lowest||j===highest||j%32===0)
      checkpoints.push([j,table[0].toString(),table[1].toString(),table[2*level].toString(),table[2*level+1].toString()]);
  }
  return {level,highest,lowest,bits,states,retained_positive_terms:terms,
    first_cut_states:first,lower:table[0].toString(),upper:table[1].toString(),
    mixed_numerator:(32n*(Q-table[0])-(Q+table[1])).toString(),checkpoints};
}
if(typeof process!=="undefined" && process.argv[1]?.endsWith("backward-recurrence.mjs"))
  console.log(JSON.stringify(backwards()));
