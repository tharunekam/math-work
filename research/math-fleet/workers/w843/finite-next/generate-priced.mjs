import {pathToFileURL} from "node:url";

export function weightedTree(sites,P,weightedLeaf=pricedWeights) {
  const leaf=weightedLeaf(sites,P);
  if(leaf)return leaf;
  if(!P.length)throw Error("a true cover reached the generator");
  const p=P[0],remaining=P.slice(1);
  return {prime:p,children:Array.from({length:p},(_,r)=>weightedTree(sites.filter(n=>n%p!==r),remaining,weightedLeaf))};
}

function makeProfiles(cutoff,length,pairs,weightedLeaf) {
  const primes=[];
  for(let p=2;p<=cutoff;p++){let prime=true;for(let q=2;q*q<=p;q++)if(p%q===0){prime=false;break;}if(prime)primes.push(p);}
  const all=Array.from({length},(_,i)=>i+1);

  const profiles=[];
  for(const [b,c] of pairs){
    const sites=all.filter(n=>n%2!==0&&n%3!==b&&n%5!==c);
    profiles.push({profile:[0,b,c],tree:weightedTree(sites,primes.slice(3),weightedLeaf)});
  }
  return profiles;
}

function pricedWeights(sites, primes) {
  if (!sites.length) return null;
  const bins = primes.map(prime => {
    const residues = Array.from({length:prime}, () => []);
    for(let i=0;i<sites.length;i++) residues[sites[i]%prime].push(i);
    return residues.filter(row => row.length);
  });
  const columns = bins.flatMap((rows,group)=>rows.map(sites=>({group,sites})));
  function certificate(weights) {
    const mass=weights.reduce((s,w)=>s+w,0);
    const cost=bins.reduce((s,rows)=>s+Math.max(...rows.map(row=>row.reduce((a,i)=>a+weights[i],0))),0);
    if(cost>=mass)return null;
    let divisor=0;
    for(const weight of weights){let a=divisor,b=weight;while(b){const r=a%b;a=b;b=r;}divisor=a;}
    return {type:"weights",sites:sites.flatMap((site,i)=>weights[i]?[[site,weights[i]/divisor]]:[])};
  }
  const one=certificate(sites.map(()=>1));
  if(one)return one;
  const m=sites.length+primes.length;
  const slackStart=columns.length+1;
  const basis=Array.from({length:m},(_,i)=>slackStart+i);
  const outside=[0];
  const used=new Uint8Array(columns.length);
  const table=Array.from({length:m},(_,i)=>[Number(i<sites.length)]);
  const rhs=Float64Array.from(basis,(_,i)=>Number(i>=sites.length));
  const costs=[1], epsilon=1e-8;
  let value=0, degenerate=0;
  for(let pivot=0;pivot<16000;pivot++) {
    let entering=-1;
    for(let j=0;j<costs.length;j++) if(costs[j]>epsilon&&(entering<0||
      (degenerate>2*m ? outside[j]<outside[entering] : costs[j]>costs[entering]+epsilon||
       (Math.abs(costs[j]-costs[entering])<=epsilon&&outside[j]<outside[entering]))))entering=j;
    if(entering<0) {
      if(value>=1-1e-7)return null;
      const shadow=new Float64Array(m);
      const slackCol=new Int32Array(m).fill(-1),slackRow=new Int32Array(m).fill(-1);
      outside.forEach((id,j)=>{if(id>=slackStart){const k=id-slackStart;shadow[k]=-costs[j];slackCol[k]=j;}});
      basis.forEach((id,i)=>{if(id>=slackStart)slackRow[id-slackStart]=i;});
      const siteWeights=Array.from(shadow.slice(0,sites.length),w=>Math.max(0,w));
      for(const scale of [1,2,4,8,16,32,64,128,256,512,1024,4096,16384,65536,1e6]) {
        const proof=certificate(siteWeights.map(w=>Math.round(w*scale)));
        if(proof)return proof;
      }
      const pending=Array.from({length:primes.length},()=>[]);
      columns.forEach((col,k)=>{
        if(used[k])return;
        const price=col.sites.reduce((s,i)=>s+shadow[i],0)-shadow[sites.length+col.group];
        if(price>epsilon)pending[col.group].push({k,price});
      });
      const additions=pending.flatMap(row=>row.sort((a,b)=>b.price-a.price||a.k-b.k).slice(0,3));
      if(!additions.length)return null;
      for(const {k,price} of additions){
        const col=columns[k];
        const vector=new Float64Array(m);
        function addSlack(index,coef) {
          const j=slackCol[index];
          if(j>=0){for(let r=0;r<m;r++)vector[r]+=coef*table[r][j];}
          else vector[slackRow[index]]+=coef;
        }
        addSlack(sites.length+col.group,1);
        for(const i of col.sites)addSlack(i,-1);
        outside.push(1+k);used[k]=1;costs.push(price);
        for(let i=0;i<m;i++)table[i].push(vector[i]);
      }
      continue;
    }
    let leaving=-1,minimum=Infinity;
    for(let i=0;i<m;i++)if(table[i][entering]>epsilon){
      const ratio=rhs[i]/table[i][entering];
      if(leaving<0||ratio<minimum-epsilon||
        (Math.abs(ratio-minimum)<=epsilon&&basis[i]<basis[leaving])){leaving=i;minimum=ratio;}
    }
    if(leaving<0)return null;
    degenerate=minimum<=epsilon?degenerate+1:0;
    const row=table[leaving],inv=1/row[entering],alpha=costs[entering];
    rhs[leaving]*=inv;
    for(let j=0;j<costs.length;j++)if(j!==entering)row[j]*=inv;
    row[entering]=inv;
    for(let i=0;i<m;i++)if(i!==leaving){
      const dest=table[i],a=dest[entering];
      if(Math.abs(a)<1e-13){dest[entering]=0;continue;}
      rhs[i]-=a*rhs[leaving];
      for(let j=0;j<costs.length;j++)if(j!==entering)dest[j]-=a*row[j];
      dest[entering]=-a*inv;
    }
    for(let j=0;j<costs.length;j++)if(j!==entering)costs[j]-=alpha*row[j];
    costs[entering]=-alpha*inv;value+=alpha*rhs[leaving];
    [outside[entering],basis[leaving]]=[basis[leaving],outside[entering]];
  }
  return null;
}
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url) {
  const [cutoff,length,b,c] = process.argv.slice(2).map(Number);
  if(process.argv.length!==6 || ![cutoff,length,b,c].every(Number.isSafeInteger) ||
     cutoff<5 || length<2 || length%2 || b<0 || b>=3 || c<0 || c>=5) {
    throw Error("expected a prime cutoff, a positive even length and residues modulo 3 and 5");
  }
  const [profile]=makeProfiles(cutoff,length,[[b,c]],pricedWeights);
  console.log(JSON.stringify(profile));
}
