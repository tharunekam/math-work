function census() {
  const primes = [2,3,5,7,11,13,17,19];
  const cutoffs = [7,11,13,17,19];
  const oldCutoffs = [2,3,5,7,11];
  return cutoffs.map(x => {
    const fullPrimes = primes.filter(p=>p<=x);
    const modulus = fullPrimes.reduce((a,p)=>a*p,1);
    const excluded = new Uint8Array(modulus+1);
    for (const p of fullPrimes)
      for (let n=0;n<=modulus;n+=p) excluded[n]=1;
    const layers = oldCutoffs.filter(u=>u<=x).map(u=>{
      const product = primes.filter(p=>p<=u).reduce((a,p)=>a*p,1);
      return {u,product,profile:new Uint16Array(product)};
    });
    let run = 0, maximum = 0, firstMaximum = 0;
    for(let t=modulus-1;t>=0;--t) {
      run=excluded[t+1]?run+1:0;
      if(run>=maximum) { maximum=run; firstMaximum=t; }
      for(const row of layers) {
        const old=t%row.product;
        if(run>row.profile[old]) row.profile[old]=run;
      }
    }
    return {x,modulus,maximum,firstMaximum,layers:layers.map(({u,product,profile})=>{
      const differences=Array.from(profile,v=>maximum-v);
      const maxLoss=Math.max(...differences);
      const counts={};
      let totalLoss=0;
      for(let t=0;t<product;++t) {
        const loss=differences[t];
        const distance=(t-firstMaximum%product+product)%product;
        if(loss>distance)throw Error('CRT forward shift');
        const next=(t+1)%product;
        if(profile[next]+1<profile[t])throw Error('one-step transport');
        counts[loss]=(counts[loss]||0)+1;
        totalLoss+=loss;
      }
      return {u,product,maxLoss,zeroPhaseOptimum:profile[0],totalLoss,counts};
    })};
  });
}

function independent(censusRows) {
  const primes = [2,3,5,7,11,13,17,19];
  let period=1, residues=new Uint32Array([0]);
  const results=[];
  for (const p of primes) {
    const next=new Uint32Array(residues.length*(p-1));
    let n=0;
    for(let a=0;a<p;++a) for(const old of residues) {
      const t=old+a*period;
      if(t%p!==0) next[n++]=t;
    }
    if(n!==next.length)throw Error("wheel lift");
    period*=p; residues=next;
    const expected=censusRows.find(x=>x.x===p);
    if(!expected)continue;
    const gates=[];
    for(const layer of expected.layers) {
      const m=layer.product;
      const maximaByUnitPhase=new Uint16Array(m);
      for(let i=0;i<residues.length;++i) {
        const root=residues[i];
        const nextUnit=i+1<residues.length?residues[i+1]:residues[0]+period;
        const length=nextUnit-root-1;
        if(length>maximaByUnitPhase[root%m]) maximaByUnitPhase[root%m]=length;
      }
      const counts={}, results=[];
      let total=0,maxLoss=0;
      for(let target=0;target<m;++target) {
        let best=0;
        for(let root=0;root<m;++root) {
          const candidate=maximaByUnitPhase[root]-(target-root+m)%m;
          if(candidate>best) best=candidate;
        }
        results.push(best);
        const loss=expected.maximum-best;
        counts[loss]=(counts[loss]||0)+1;
        total+=loss;if(loss>maxLoss)maxLoss=loss;
      }
      if(total!==layer.totalLoss||maxLoss!==layer.maxLoss||
        results[0]!==layer.zeroPhaseOptimum||
        JSON.stringify(counts)!==JSON.stringify(layer.counts))throw Error("profile mismatch");
      function coprime(a,b) {
        while(b>0) [a,b]=[b,a%b];
        return a===1;
      }
      function age(c) {
        let d=0;
        while(!coprime((c-d+m)%m,m))++d;
        return d;
      }
      let ageSum=0,maxAge=0,lowerSum=0,units=0;
      for(let c=0;c<m;++c) {
        const oldAge=age(c);
        const sharper=oldAge+age((c+expected.maximum+1-oldAge+m)%m);
        ageSum+=oldAge;lowerSum+=sharper;
        maxAge=Math.max(maxAge,oldAge);
        if(coprime(c,m))++units;
        if(expected.maximum-results[c]<sharper)throw Error("two endpoint deficit");
        if(!coprime(c+results[c]+1,m))throw Error("terminal old unit");
      }
      if(maxLoss<maxAge||2*ageSum*units<m*(m-units))throw Error("forced deficit");
      gates.push({u:layer.u,distinctStarts:m,fullUnits:residues.length,earlyUnits:units,minimumMeanLossNumerator:ageSum,sharperMeanLossNumerator:lowerSum,attainedWorstOldAge:maxAge});
    }
    results.push({x:p,gates});
  }
  return results;
}

const profiles=census();
console.log(JSON.stringify({profiles,independent:independent(profiles)},null,2));
