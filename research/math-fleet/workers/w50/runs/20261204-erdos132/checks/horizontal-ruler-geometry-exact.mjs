// Exact rational horizontal motions for arbitrary layouts, including adversarial coincidences.
// Positions have initial common denominator D. At time 1/k the common denominator is k*D.
const mark=(n,i)=>n*n*i+i*i;
function make(n,D,mode,seed) {
  return Array.from({length:Number(n)},(_,z)=>{
    const i=BigInt(z), v=mark(n,i);
    if(mode===0) return [0n,0n];
    if(mode===1) return [-v,0n]; // Every point coincides at the first trial.
    if(mode===2) return [(i%3n)*D-v,(i/3n)*D]; // Grid with repeated lengths at first trial.
    if(mode===3) return [(i*i+seed)%13n*D,(3n*i+seed)%7n*D];
    if(mode===4) return [(i*i+seed)%13n*D-v,(3n*i+seed)%7n*D];
    return [((i*i*i+13n*seed)%37n)-18n,((i+5n*seed)%11n)-5n];
  });
}
function run() {
  let cases=0,trials=0,failed=0,maxTrials=0,certifiedDistances=0,firstTrialExceptions=0;
  for(let n=0n;n<=25n;n++) for(const h of [10n,1000n,1000000n])
    for(let mode=0;mode<6;mode++) for(let seed=0n;seed<3n;seed++){
      const N=n*(n-1n)/2n, M=n*n*n*h+1n, D=M+1n;
      const init=make(n,D,mode,seed); cases++;
      let used=0,found=false;
      for(let k=M+1n;k<=M+N*N+1n;k++){
        used++; trials++;
        const S=init.map(([x,y],i)=>[k*x+D*mark(n,BigInt(i)),k*y]);
        if(S.some((_,i)=>mark(n,BigInt(i))*h>=k)) throw Error("site movement bound");
        const seen=new Set();
        for(let i=0;i<S.length;i++) for(let j=i+1;j<S.length;j++){
          const dx=S[i][0]-S[j][0],dy=S[i][1]-S[j][1];
          seen.add(dx*dx+dy*dy);
        }
        if(seen.size===Number(N)&&!seen.has(0n)){found=true;certifiedDistances+=seen.size;break}
        if(used===1) firstTrialExceptions++;
      }
      if(!found)failed++;
      maxTrials=Math.max(maxTrials,used);
    }
  if(failed)throw Error("reciprocal search bound");
  return {scope:"Exact rational replay of horizontal ruler perturbations",
    n_min:0,n_max:25,epsilon_denominators:[10,1000,1000000],
    deterministic_layouts:6,seeds:3,configurations:cases,reciprocal_trials:trials,
    first_trial_exceptions:firstTrialExceptions,maximum_trials:maxTrials,
    verified_distinct_positive_squared_lengths:certifiedDistances,failures:failed};
}
process.stdout.write(JSON.stringify(run(),null,2)+"\n");
