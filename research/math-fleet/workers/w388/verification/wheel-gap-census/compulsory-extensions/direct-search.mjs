function directExclusion(rank, width, forced, omitted) {
  const period=forced.reduce((p,q)=>p*q,1);
  const candidates=[];
  for(let n=3;n<width;n+=2){
    let prime=true;
    for(let t=2;t*t<=n;t++) if(n%t===0) prime=false;
    if(prime && n!==omitted && !forced.includes(n)) candidates.push(n);
  }
  let nodes=0,leaves=0,minimum=Infinity;
  function check(sites,at,slots){
    nodes++;
    if(sites.length<=slots) return false;
    if(!slots || at===candidates.length){leaves++;minimum=Math.min(minimum,sites.length-slots);return true;}
    const remaining=Array(slots).fill(1);let current;
    for(let j=at;j<candidates.length;j++){
      const p=candidates[j],counts=new Uint16Array(p);
      let best=0;
      for(let i=sites.length-1;i>=0;i--) best=Math.max(best,++counts[sites[i]%p]);
      if(at===j) current=counts;
      else remaining.push(best);
    }
    remaining.sort((a,b)=>b-a);
    const other=remaining.slice(0,slots-1).reduce((a,b)=>a+b,0);
    const absent=other+remaining[slots-1],edge=other+Math.max(...current);
    if(Math.max(absent,edge)<sites.length){leaves++;minimum=Math.min(minimum,sites.length-Math.max(absent,edge));return true;}
    if(absent>=sites.length && !check(sites,at+1,slots)) return false;
    const p=candidates[at];
    for(let r=p-1;r>=0;r--) if(current[r]>=2 && current[r]+other>=sites.length){
      if(!check(sites.filter(n=>n%p!==r),at+1,slots-1)) return false;
    }
    return true;
  }
  const phases=[];
  for(let a=0;a<period;a++){
    const left=[];
    for(let n=1;n<=width;n++) if(forced.every(q=>(a+n)%q!==0))left.push(n);
    const start=nodes;
    if(!check(left,0,rank-1-forced.length))return {success:false,firstSurvivingPhase:a,nodes};
    phases.push(nodes-start);
  }
  return {success:true,rank,width,forced,omitted,period,nodes,leaves,minimum,phase_node_counts:phases};
}
const [rank,width,omitted,...forced]=process.argv.slice(2).map(Number);
if (![rank,width,omitted,...forced].every(n=>Number.isInteger(n)&&n>=2)) throw Error("provide rank, half-width, omitted prime and forced odd primes");
console.log(JSON.stringify(directExclusion(rank,width,forced,omitted)));
