"use strict";
// Enumerate legal band orders by placing successive weights in still-free bands.
// Fill all free bands with the next weight. This is an entrywise lower matrix
// for every completion. A permanent strictly above the incumbent closes that subtree.
function enumerate(n, first, maximum=Infinity) {
  if(n<3 || n>12) throw Error("this implementation requires an exactly represented natural permanent");
  const top=2**n, rows=new Uint8Array(top), bitIndex=new Uint8Array(top);
  for(let i=0;i<n;i++)bitIndex[1<<i]=i;
  const dist=Array.from({length:n},(_,r)=>Uint8Array.from({length:n},(_,c)=>Math.abs(r-c)));
  for(let m=1;m<top;m++)rows[m]=rows[m&(m-1)]+1;
  const dp=new Float64Array(top), A=dist.map(x=>new Float64Array(n));
  let threshold=Infinity;
  function perm(bands,low) {
    for(let r=0;r<n;r++)for(let c=0;c<n;c++){const d=dist[r][c];A[r][c]=d?(bands[d]||low):0;}
    dp[0]=1;
    for(let m=1;m<top;m++){
      const row=A[rows[m]-1];let v=0;
      for(let rem=m;rem;rem&=rem-1){const b=rem&-rem;v+=row[bitIndex[b]]*dp[m^b];if(v>=threshold){v=threshold;break;}}
      dp[m]=v;
    }
    return dp[top-1];
  }
  const natural=[1,0,1,4,64,1152,34372,1335008,69599744,4577345152,374491314176,37154032517376,4402467119882240][n];
  threshold=natural+1;
  const identity=Array.from({length:n},(_,i)=>i);
  if(perm(identity,0)!==natural)throw Error("natural calibration");
  const factorial=[1];for(let k=1;k<n;k++)factorial[k]=k*factorial[k-1];
  const f=new Uint8Array(n),nodes=Array(n+1).fill(0),cut=Array(n+1).fill(0),solutions=[];
  let visits=0,covered=0,stopped=false;
  f[first]=1;
  function search(low,left) {
    if(visits>=maximum){stopped=true;return;}
    visits++;nodes[low]++;
    const v=perm(f,low);
    if(v>natural){cut[low]++;covered+=factorial[left];return;}
    if(left===1){
      const complete=Array.from(f,(x,d)=>d?x||low:0);
      solutions.push({bands:complete,value:String(v)});covered++;return;
    }
    for(let d=1;d<n;d++)if(f[d]===0){
      f[d]=low;search(low+1,left-1);f[d]=0;if(stopped)return;
    }
  }
  search(2,n-2);
  if(!stopped && covered!==factorial[n-2])throw Error("factorial coverage");
  return {n,first,visits,covered,stopped,nodes,cut,solutions,natural:String(natural)};
}
module.exports={enumerate};
if(require.main===module)console.log(JSON.stringify(enumerate(Number(process.argv[2]),Number(process.argv[3])),null,2));