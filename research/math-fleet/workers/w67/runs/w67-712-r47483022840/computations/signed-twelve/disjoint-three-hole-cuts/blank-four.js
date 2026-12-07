
function verifyBlankFourArithmetic() {
  const forks=d=>d*(d-1)/2;
  let tuples=0,budgetTuples=0,tightTuples=0,maximum=0;
  for(let a=0;a<=5;a++)for(let b=0;b<=5;b++)for(let c=0;c<=5;c++)for(let d=0;d<=5;d++){
    tuples++;
    const degrees=[a,b,c,d];
    if(a+b+c+d>8)continue;
    budgetTuples++;
    const total=degrees.reduce((sum,value)=>sum+forks(value),0);
    maximum=Math.max(maximum,total);
    if(total>13)throw Error("four-row maximum");
    if(total===10){
      tightTuples++;
      if(degrees.filter(value=>value===5).length!==1||degrees.some(value=>value!==5&&value>1))throw Error("ten-fork pattern");
    }
  }
  const outsideLoss=Array.from({length:5},(_,d)=>10-forks(d));
  if(outsideLoss.some(loss=>loss<4))throw Error("outside fork loss");
  for(const d of [0,1]){
    if(forks(d)!==0||22%4===0)throw Error("supported fork congruence");
  }
  return {status:"PASS",tuples,budgetTuples,maximumForks:maximum,tenForkTuples:tightTuples,outsideLoss,lowSupportedForkResidue:22%4};
}

module.exports={verifyBlankFourArithmetic};
