"use strict";

function oddFiber(rows,horizon,changeBy,options={}) {
  const weights=[1,3,5,7,9], limit=options.limit??Infinity;
  const words=weights.map(k=>rows[k-1]);
  if(!Number.isInteger(horizon)||horizon<changeBy||changeBy<1||horizon>200 ||
     words.some((w,i)=>!/^([+-])*$/.test(w)||w.length<Math.floor(horizon/weights[i])))throw Error("bad input");
  const target=Array(horizon+1).fill(0);target[0]=1;
  for(let i=0;i<weights.length;i++) {
    const prev=target.slice(),k=weights[i];
    for(let j=1;k*j<=horizon;j++) {
      const s=words[i][j-1]==="+" ? 1:-1;
      for(let n=k*j;n<=horizon;n++)target[n]+=s*prev[n-k*j];
    }
  }
  const signed=weights.map(()=>new Int8Array(horizon+1));
  const prod=Array.from({length:6},()=>new Int32Array(horizon+1));
  for(const p of prod)p[0]=1;
  for(const r of signed)r[0]=1;
  const layer=Array(horizon+1).fill(0),offsets=Array.from({length:horizon+1},()=>new Int32Array(5));
  const active=Array.from({length:horizon+1},(_,n)=>weights.flatMap((k,i)=>n%k===0?[i]:[]));
  let visits=0,leaves=0,capped=false,stopped=false,eligible=0,best=0;
  function dfs(n,changed) {
    if(++visits>limit){capped=true;return}
    const d=offsets[n],a=active[n];let residual=target[n];
    for(let i=0;i<5;i++) {
      const k=weights[i];let v=0;
      for(let j=1;j*k<n;j++)v+=signed[i][j]*prod[i][n-j*k];
      d[i]=v;residual-=v;
    }
    if(Math.abs(residual)>a.length || (residual-a.length)%2) return;
    for(let mask=0;mask<(n===1?1:2**a.length);mask++) {
      let total=0,modified=changed;
      for(let j=0;j<a.length;j++){
        const i=a[j],m=n/weights[i],sgn=(mask>>j)&1 ? -1:1;
        signed[i][m]=sgn;total+=sgn;
        if(n<=changeBy && sgn!==(words[i][m-1]==="+"?1:-1))modified=true;
      }
      if(total!==residual || (n>=changeBy&&!modified))continue;
      let current=0;
      for(let i=0;i<5;i++){
        current+=d[i]+(n%weights[i]===0?signed[i][n/weights[i]]:0);
        prod[i+1][n]=current;
      }
      layer[n]++;best=Math.max(best,n);
      if(n===changeBy)eligible++;
      if(n===horizon) {
        leaves++;
        const output=rows.map((w,i)=>w.slice(0,Math.floor(horizon/(i+1))));
        for(let i=0;i<5;i++)output[weights[i]-1]=Array.from(signed[i].slice(1,1+Math.floor(horizon/weights[i])),s=>s===1?"+":"-").join("");
        if(options.onLeaf?.(output)===false){stopped=true;return}
      } else dfs(n+1,modified);
      if(stopped||capped)return;
    }
  }
  dfs(1,false);
  return {weights,horizon,change_by:changeBy,visits,leaves,eligible,best,capped,stopped,layer};
}
module.exports={oddFiber};
