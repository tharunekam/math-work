"use strict";
const {makeOracle}=require("./band-permanent");
function enumeration(n, placed, limit=Infinity) {
  if(n<3||n>21||placed.length<1||placed.length>=n-1||new Set(placed).size!==placed.length||
     placed.some(d=>!Number.isInteger(d)||d<1||d>=n))throw Error("incorrect prefix");
  const cap=2**n, ranks=new Uint8Array(cap), idx=new Uint8Array(cap);
  for(let i=0;i<n;i++)idx[1<<i]=i;
  for(let i=1;i<cap;i++)ranks[i]=1+ranks[i&(i-1)];
  const ds=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Math.abs(i-j)));
  const a=ds.map(row=>new Float64Array(n)),dp=new Float64Array(cap);
  const f=new Uint8Array(n);placed.forEach((d,i)=>{f[d]=i+1;});
  const ref=makeOracle(n), natural=ref.value(Array.from({length:n},(_,i)=>i),true);
  const q=[0],scale=[1]; let largest=1n;
  for(let j=1;j<=n;j++){
    largest*=BigInt(j*(n-1));
    q[j]=Math.max(0,largest.toString(2).length-40);
    scale[j]=2**(q[j-1]-q[j]);
  }
  const bound=Number(natural>>BigInt(q[n]));
  function lower(low) {
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)a[i][j]=ds[i][j]?(f[ds[i][j]]||low):0;
    dp[0]=1;
    for(let m=1;m<cap;m++){
      const k=ranks[m],row=a[k-1];let s=0;
      for(let t=m;t;t&=t-1){const b=t&-t;s+=dp[m^b]*row[idx[b]];}
      dp[m]=Math.floor(s*scale[k]);
    }
    return dp[cap-1];
  }
  const factorial=[1];for(let i=1;i<n;i++)factorial[i]=i*factorial[i-1];
  let der0=1n,der1=0n;
  for(let j=2;j<=n;j++){const next=BigInt(j-1)*(der0+der1);der0=der1;der1=next;}
  const threshold=natural**BigInt(n-1)/der1**BigInt(n-1);
  const powers=Array.from({length:n},(_,d)=>Array.from({length:n},(_,v)=>BigInt(v)**BigInt(2*(n-d))));
  function separated(low) {
    let product=1n, next=low;
    for(let d=1;d<n;d++)product*=powers[d][f[d]||next++];
    return product>threshold;
  }
  let amgmCuts=0;
  const cut=Array(n+1).fill(0), solutions=[];
  let visited=0,covered=0,completeLeaves=0,stopped=false;
  function dfs(w) {
    if(visited>=limit){stopped=true;return;}visited++;
    const left=n-w;
    if(separated(w)){amgmCuts++;cut[w]++;covered+=factorial[left];return;}
    if(lower(w)>bound){cut[w]++;covered+=factorial[left];return;}
    if(left===1){
      completeLeaves++;covered++;
      const bands=Array.from(f,(x,d)=>d?x||w:0),v=ref.value(bands,true);
      if(v<=natural)solutions.push({bands,value:String(v)});return;
    }
    for(let d=1;d<n;d++)if(!f[d]){
      f[d]=w;dfs(w+1);f[d]=0;if(stopped)return;
    }
  }
  dfs(placed.length+1);
  if(!stopped&&covered!==factorial[n-1-placed.length])throw Error("factorial coverage");
  return {n,placed,visits:visited,covered,completeLeaves,stopped,cut,solutions,natural:String(natural),scaleExp:q[n],amgmCuts};
}
module.exports={enumeration};
if(require.main===module)console.log(JSON.stringify(enumeration(Number(process.argv[2]),process.argv.slice(3).map(Number)),null,2));