/** Independently check the complete 25-bit table using exact safe integers.
 * Each quotient is certified by the integer lower and upper multiplication tests. */
export function checkedHorner25() {
  const D=1229,Q=33554432, rows=2*(D+1), checkpoints=[];
  let table=new Float64Array(rows), quotients=0, maxNumerator=0, maxEntry=0;
  function up(n,d) {
    if(!Number.isSafeInteger(n)||!Number.isSafeInteger(d)||d<=0)throw Error("unsafe dividend");
    const f=Math.floor(n/d), low=f*d, high=(f+1)*d;
    if(!Number.isSafeInteger(low)||!Number.isSafeInteger(high)||low>n||n>=high)
      throw Error("inexact integer quotient");
    quotients++;maxNumerator=Math.max(maxNumerator,n);
    return f+Number(n!==low);
  }
  for(let j=3;j<=511;j++){
    const den=125*j,c=j+1,next=new Float64Array(rows);
    for(let i=0;i<rows;i++){
      const cost=Math.floor(i/2),parity=i%2, successor=[];
      for(let k=0;;k++){
        const a=cost+k*c,p=(parity+k)%2;
        if(k>0&&p===0&&5*a+12*c>5*D)break;
        successor.push(table[2*(a>D?D:a)+p]);
      }
      let result=Q;
      for(let k=successor.length;k>0;k--)result=successor[k-1]+up(139*result,den*k);
      next[i]=up(den*result,den-139);
      maxEntry=Math.max(maxEntry,next[i]);
    }
    table=next;
    if(j===3||j===511||j%32===0)checkpoints.push([j,...[table[0],table[1],table[2*D],table[2*D+1]].map(String)]);
  }
  return {Q,states:rows*509,quotients,max_numerator:maxNumerator,max_entry:maxEntry,
    lower:String(table[0]),upper:String(table[1]),mixed_numerator:String(32*(Q-table[0])-(Q+table[1])),checkpoints};
}
if(typeof process!=="undefined"&&process.argv[1]?.endsWith("verify-horner-25.mjs"))
  console.log(JSON.stringify(checkedHorner25()));
