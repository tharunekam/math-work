function checkInverseThresholds() {
  const limit=900, primes=[], pi=new Uint32Array(limit+1);
  for(let u=0;u<=limit;u++){
    pi[u]=primes.length;
    if(u<2)continue;
    let ok=true;
    for(let d=2;d*d<=u;d++)if(u%d===0){ok=false;break;}
    if(ok)primes.push(u);
  }
  let settings=0, comparisons=0, leastChecks=0, truncated=0, clipped=0, inherited=0;
  for(let k=1;k<=9;k++)for(const center of [0,1,7])for(const offset of [0,1,7,25])for(const cap of [1,5,12,31]){
    settings++;
    function step(x){const raw=k*(x+center)-offset;const rank=pi[Math.max(0,raw)];return Math.max(x,Math.min(cap,rank+1));}
    function inverse(b){if(b===1)return 1;return Math.max(1,Math.min(b,Math.floor((primes[b-2]+offset)/k)+1-center));}
    for(let t=1;t<=cap;t++){
      let cut=t;
      const iterates=Array.from({length:81},(_,i)=>i+1);
      for(let n=0;n<=6;n++){
        let first=0;
        for(let i=0;i<iterates.length;i++){
          const x=i+1, hit=iterates[i]>=t;
          if(hit&&!first)first=x;
          if(hit!==(cut<=x))throw Error(JSON.stringify({k,center,offset,cap,t,n,x,cut}));
          comparisons++;
          iterates[i]=step(iterates[i]);
        }
        if(first!==cut)throw Error("First element differs");
        leastChecks++;
        cut=inverse(cut);
      }
    }
    for(let x=1;x<=81;x++){
      const raw=k*(x+center)-offset, rank=pi[Math.max(0,raw)];
      truncated+=Number(raw<0);
      clipped+=Number(rank+1>cap);
      inherited+=Number(x>Math.min(cap,rank+1));
    }
  }
  return {parameter_settings:settings,finite_horizons:[0,6],positive_starts:[1,81],comparisons,least_start_checks:leastChecks,
    truncated_arguments:truncated,cap_active:clipped,input_branch_active:inherited,errors:[]};
}
console.log(JSON.stringify(checkInverseThresholds(),null,2));
