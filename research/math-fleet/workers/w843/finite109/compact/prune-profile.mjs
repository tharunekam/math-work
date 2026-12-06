import {readFileSync} from "node:fs";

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

function pruneProfile(row, cutoff, length, leaf) {
  const primes=Array.from({length:cutoff-1},(_,i)=>i+2).filter(p=>{for(let k=2;k*k<=p;k++)if(p%k===0)return false;return true;});
  const sites=Array.from({length},(_,i)=>i+1).filter(n=>row.profile.every((r,i)=>n%primes[i]!==r));
  function prune(node,live,free){
    if(!node.prime)return node;
    const direct=leaf(live,free);if(direct)return direct;
    const p=node.prime,next=free.filter(q=>q!==p);
    return {prime:p,children:node.children.map((c,r)=>prune(c,live.filter(n=>n%p!==r),next))};
  }
  return {profile:row.profile,tree:prune(row.tree,sites,primes.slice(3))};
}
const [file,limit,width]=process.argv.slice(2);
const cutoff=Number(limit),length=Number(width);
if(process.argv.length!==5||!Number.isSafeInteger(cutoff)||cutoff<5||!Number.isSafeInteger(length)||length<=0){
 throw Error("expected a source profile path, a prime cutoff and a positive interval length");
}
const row=JSON.parse(readFileSync(file,"utf8"));
console.log(JSON.stringify(pruneProfile(row,cutoff,length,pricedWeights)));
