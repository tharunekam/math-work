export function scanTypes(sets,types,firstMin,firstMax,memberLimit=0){
 const target=sets.map(labels=>labels.reduce((v,k)=>v|(1n<<BigInt(k)),0n)),profile=Array(types),maskLimit=(1n<<41n)-1n;
 let partitions=0;const results=sets.map(()=>({heights:0,vertexCapacity:0,nodes:0,solutions:0,first:null}));
 const which=Array.from({length:1<<types},(_,m)=>{const a=[];for(let b=m;b;b&=b-1)a.push(31-Math.clz32(b&-b));return a;});
 function assign(labels,rowWeights,opts,stats){
  const n=rowWeights.length;
  const capacity=Array(n).fill(134),moves=Array(labels.length);
  function propagate(lists){
    for(let j=0;j<n;j++){const goal=capacity[j],bit=1<<j;let sum=0,required=0,can=1n;
      for(const [i,available] of lists){const k=labels[i];let omit=false,short=false,long=false;
        for(const [m,w] of available){if(m&bit){if(w===k)short=true;else long=true;}else omit=true;}
        if(!short&&!long)continue;sum+=long?k+1:k;if(!omit)required+=short?k:k+1;
        let next=omit?can:0n;if(short)next|=can<<BigInt(k);if(long)next|=can<<BigInt(k+1);can=next&((1n<<135n)-1n);
      }
      if(sum<goal||required>goal||!(can&(1n<<BigInt(goal))))return false;
    }return true;
  }
  function dfs(lists){
    stats.nodes++;if(!lists.length)return capacity.every(q=>q===0);
    let ix=0;for(let i=1;i<lists.length;i++)if(lists[i][1].length<lists[ix][1].length)ix=i;
    if(lists[ix][1].length>1&&!propagate(lists))return false;
    const [i,alternatives]=lists[ix];for(const [mask,w] of alternatives){const nodes=which[mask];if(nodes.some(v=>capacity[v]<w))continue;
      for(const v of nodes)capacity[v]-=w;const next=[];let valid=true;
      for(let j=0;j<lists.length;j++)if(j!==ix){const [k,old]=lists[j],allowed=old.filter(([m,span])=>which[m].every(v=>capacity[v]>=span));if(!allowed.length){valid=false;break;}next.push([k,allowed]);}
      moves[i]=[mask,w];if(valid&&dfs(next))return true;
      for(const v of nodes)capacity[v]+=w;
    }return false;}
  return dfs(opts.map((q,i)=>[i,q]))?moves:null;
 }
 function visit(i,left,min,reach){
  if(left<min*(types-i)||left>40*(types-i))return;
  if(i===types){partitions++;const all=reach|(reach>>1n);const ids=[];for(let j=0;j<sets.length;j++)if((all&target[j])===target[j])ids.push(j);if(!ids.length)return;
    const byHeight=Array.from({length:41},()=>[]),subsetSum=new Uint16Array(1<<types);
    if(memberLimit===2){for(let u=0;u<types;u++){byHeight[profile[u]].push(1<<u);for(let v=0;v<u;v++)if(profile[u]+profile[v]<=40)byHeight[profile[u]+profile[v]].push((1<<u)|(1<<v));}}
    else for(let m=1;m<subsetSum.length;m++){const bit=m&-m;subsetSum[m]=subsetSum[m^bit]+profile[31-Math.clz32(bit)];
      if(subsetSum[m]>40)continue;if(memberLimit){let s=m,t=0;while(s){s&=s-1;t++;}if(t>memberLimit)continue;}
      byHeight[subsetSum[m]].push(m);}
    for(const j of ids){const K=sets[j],stats=results[j],opts=[];let usable=true;const max=Array(types).fill(0);
      for(const k of K){const small=byHeight[k],large=byHeight[k+1];if(!small.length&&!large.length){usable=false;break;}
        let longSupport=0,shortSupport=0;for(const m of small)longSupport|=m;for(const m of large)shortSupport|=m;
        for(let q=0;q<types;q++)if(longSupport&(1<<q))max[q]+=k+1;else if(shortSupport&(1<<q))max[q]+=k;
        opts.push(small.map(m=>[m,k+1]).concat(large.map(m=>[m,k])));
      }
      if(!usable)continue;stats.heights++;if(max.some(s=>s<134))continue;stats.vertexCapacity++;
      const m=assign(K,profile,opts,stats);if(m){stats.solutions++;if(!stats.first)stats.first={weights:[...profile],assignments:m};}
    }return;
  }
  const lo=i?min:Math.max(min,firstMin),hi=Math.min(40,Math.floor(left/(types-i)),i?40:firstMax);
  for(let w=lo;w<=hi;w++){profile[i]=w;visit(i+1,left-w,w,(reach|(reach<<BigInt(w)))&maskLimit);}
 }
 visit(0,134,1,1n);return {types,firstMin,firstMax,memberLimit,partitions,results};
}
