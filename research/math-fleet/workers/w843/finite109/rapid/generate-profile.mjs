function rapidWeights(sites, free, maxSteps = 192) {
  if (!sites.length) return null;
  const groups = free.map(prime => {
    const slots = Array.from({length:prime}, () => []);
    sites.forEach((n,i)=>slots[n%prime].push(i));
    return slots.filter(row=>row.length);
  });
  const degree=sites.length;
  function certificate(weights) {
    const mass=weights.reduce((s,w)=>s+w,0);
    let cost=0;
    for (const rows of groups) {
      let best=0;
      for(const row of rows) {let n=0;for(const j of row)n+=weights[j];if(n>best)best=n;}
      cost+=best;if(cost>=mass)return null;
    }
    let d=0;for(const n of weights){let a=d,b=n;while(b){const t=a%b;a=b;b=t;}d=a;}
    return {type:"weights",sites:sites.flatMap((site,j)=>weights[j]?[[site,weights[j]/d]]:[])};
  }
  const uniform=Array(degree).fill(1), easy=certificate(uniform);
  if(easy)return easy;
  let weights=Float64Array.from(uniform);const gradient=new Float64Array(degree);
  const costs=groups.map(rows=>new Float64Array(rows.length));
  const scaleList=[1,2,3,4,6,8,12,16,24,32,48,64,96,128,256,512,1024,4096,16384,65536];
  for(let t=1;t<=maxSteps;t++){
    gradient.fill(0);let cap=0;
    for(let i=0;i<groups.length;i++){
      const rows=groups[i],values=costs[i];let max=0;
      for(let j=0;j<rows.length;j++){let value=0;for(const n of rows[j])value+=weights[n];values[j]=value;if(value>max)max=value;}
      cap+=max;const down=max*(1-1e-10); let ties=0;
      for(const v of values)if(v>=down)ties++;
      for(let j=0;j<rows.length;j++)if(values[j]>=down)for(const n of rows[j])gradient[n]+=1/ties;
    }
    if(cap<degree*(1-1e-9)){
      for(const scale of scaleList){const candidate=certificate(Array.from(weights,w=>Math.round(w*scale)));if(candidate)return candidate;}
    } else if((t&15)===0){const candidate=certificate(Array.from(weights,w=>Math.round(w)));if(candidate)return candidate;}
    const rate=0.55/Math.sqrt(t);let total=0;
    for(let i=0;i<degree;i++){weights[i]*=Math.exp(-rate*gradient[i]);total+=weights[i];}
    for(let i=0;i<degree;i++)weights[i]*=degree/total;
  }
  return null;
}

function makeProfiles(cutoff,length,pairs,weightedLeaf) {
  const primes=[];
  for(let p=2;p<=cutoff;p++){let prime=true;for(let q=2;q*q<=p;q++)if(p%q===0){prime=false;break;}if(prime)primes.push(p);}
  const all=Array.from({length},(_,i)=>i+1);
  function build(sites,P) {
    const leaf=weightedLeaf(sites,P);
    if(leaf)return leaf;
    if(!P.length)throw Error("a true cover reached the generator");
    const p=P[0],remaining=P.slice(1);
    return {prime:p,children:Array.from({length:p},(_,r)=>build(sites.filter(n=>n%p!==r),remaining))};
  }
  const profiles=[];
  for(const [b,c] of pairs){
    const sites=all.filter(n=>n%2!==0&&n%3!==b&&n%5!==c);
    profiles.push({profile:[0,b,c],tree:build(sites,primes.slice(3))});
  }
  return profiles;
}




const [cutoff,length,b,c]=process.argv.slice(2).map(Number);
if(process.argv.length!==6 || ![cutoff,length,b,c].every(Number.isSafeInteger) ||
   cutoff<5 || length<2 || length%2 || b<0 || b>=3 || c<0 || c>=5) {
  throw Error("expected a prime cutoff, a positive even interval length and residues modulo 3 and 5");
}
const [row]=makeProfiles(cutoff,length,[[b,c]],(sites,primes)=>rapidWeights(sites,primes,448));
console.log(JSON.stringify(row));
