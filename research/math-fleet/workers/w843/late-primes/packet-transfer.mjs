function translatePackets() {
  const reports=[];
  for(const primes of [[3],[3,5],[3,5,7]]){
    const M=primes.reduce((m,q)=>m*q,1),units=Array.from({length:M},(_,i)=>i).filter(i=>primes.every(q=>i%q!==0));
    const bins={};let checks=0,weightedSites=0,maxWidth=0,strictAtOrigin=0;
    for(let B=0;B<M;B++){
      let width=0;
      while(primes.some(q=>width%q===B%q))width++;
      if(!width)continue;
      for(const step of units){
        let inv=1;while((step*inv)%M!==1)inv++;
        for(const u of units){
          let j=(((-u*inv-B)%M)+M)%M;
          if(j===0){strictAtOrigin++;j=M;}
          for(let k=1;k<=width;k++){
            if(j<1||j+k>M)throw Error('translated block wraps across an old survivor');
            for(let t=0;t<k;t++)if(!primes.some(q=>(u+step*(j+t))%q===0))throw Error('missing translated site');
            checks++;weightedSites+=k;bins[k]=(bins[k]||0)+1;maxWidth=Math.max(maxWidth,k);
          }
        }
      }
    }
    if(strictAtOrigin)throw Error('inadmissible starting point');
    reports.push({primes,period:M,unit_count:units.length,translated_packets:checks,individual_sites:weightedSites,
      maximum_seed_width:maxWidth,by_width:bins});
  }
  return reports;
}
process.stdout.write(JSON.stringify(translatePackets(), null, 2) + "\n");
