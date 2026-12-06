"use strict";

function product(words,N,omit=new Set()){
  let p=Array(N+1).fill(0);p[0]=1;
  for(let k=1;k<=9;k++)if(!omit.has(k)){
    const next=p.slice(),s=words[k-1];
    for(let j=1;j<=s.length&&k*j<=N;j++){
      const sign=s[j-1]==="+"?1:-1;
      for(let n=k*j;n<=N;n++)next[n]+=sign*p[n-k*j];
    }
    p=next;
  }
  return p;
}

// The selected unrestricted rows from degree one, all other rows fixed through held.
// For N=held+1 all newly introduced signs in the frozen rows remain free.
function solve(seed,free,N,{limit=100000,look=15,held=N-1}={}) {
  if(!free.length||free.length>8||new Set(free).size!==free.length||N>held+1)throw Error("unsupported window");
  const rest=seed.map((s,j)=>s.slice(0,Math.floor(held/(j+1))));
  if(rest.some((s,j)=>s.length!==Math.floor(held/(j+1))))throw Error("short input");
  const K=Int32Array.from(product(rest,N,new Set(free))),full=2**free.length-1,co=Array.from({length:full+1},()=>K.slice()),C=co[full];
  const unsigned=product(Array.from({length:9},(_,i)=>'+'.repeat(Math.floor(N/(i+1)))),N);
  if(unsigned.some(v=>v>=2**30))throw Error('Integer bounds exceeded');
  let radiusCache=null;
  const fresh=Array.from({length:9},(_,i)=>i+1).filter(k=>!free.includes(k)&&N%k===0&&N>held);
  const prefix=free.map(()=>[]),counts=Array(N+1).fill(0),parity=Array(N+1).fill(0);parity[0]=1;
  for(let k=1;k<=9;k++)for(let n=k;n<=N;n++)parity[n]^=parity[n-k];
  let visits=0,capped=false,hit=null;
  function change(i,q,delta) {
    const bit=1<<i;
    for(let mask=bit;mask<=full;mask=(mask+1)|bit){
      const before=co[mask^bit],after=co[mask];
      for(let n=q;n<=N;n++)after[n]+=delta*before[n-q];
    }
  }
  function reachable(n){
    const last=Math.min(N,2*n+1,n+look);
    for(let t=n+1;t<=last;t++){
      let radius=radiusCache?.[n]?.[t-n];
      if(radius===undefined){radius=t===N?fresh.length:0;
        for(let i=0;i<free.length;i++){const k=free[i];for(let q=k*(Math.floor(n/k)+1);q<=t;q+=k)radius+=Math.abs(co[full^(1<<i)][t-q]);}
        if(radiusCache){if(!radiusCache[n])radiusCache[n]=[];radiusCache[n][t-n]=radius;}
      }
      if(Math.abs(C[t])>radius+parity[t])return false;
    }
    return true;
  }
  function dfs(n){
    if(++visits>limit){capped=true;return;}
    if(n===look+1)radiusCache=[];
    const here=[];for(let i=0;i<free.length;i++)if(n%free[i]===0)here.push(i);
    for(let mask=0;mask<2**here.length;mask++){
      for(let j=0;j<here.length;j++){
        const i=here[j],t=(mask>>j)&1?-1:1;change(i,n,t);prefix[i].push(t);
      }
      if(Math.abs(C[n])<=parity[n]+(n===N?fresh.length:0)){
        counts[n]++;
        if(n===N){
          const trial=rest.slice();
          free.forEach((k,i)=>{trial[k-1]=prefix[i].map(t=>t===1?"+":"-").join("");});
          for(let tail=0;tail<2**fresh.length;tail++){
            let sum=C[n];fresh.forEach((k,j)=>{const t=tail>>j&1?-1:1;sum+=t;trial[k-1]=rest[k-1]+(t===1?"+":"-");});
            if(Math.abs(sum)>1)continue;
            const out=product(trial,N);
            if(out.some(x=>Math.abs(x)>1))throw Error("independent replay disagrees");
            hit={rows:trial,coefficients:out};break;
          }
          if(!hit)throw Error("parity completion failed");
        }else if(reachable(n))dfs(n+1);
      }
      for(let j=here.length-1;j>=0;j--){const i=here[j],t=prefix[i].pop();change(i,n,-t);}
      if(hit||capped)break;
    }
    if(n===look+1)radiusCache=null;
  }
  dfs(1);return {free,N,held,visits,capped,complete:!capped&&!hit,maxSeen:counts.findLastIndex(x=>x>0),hit};
}
module.exports={solve,product};