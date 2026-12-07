// Exact finite penalty tables. Optional: node verify_shortfall_modulus.mjs 9
// This evaluates finite instances; the proof gives a separate stopping test.
function run(maxN=8){
  if(!Number.isInteger(maxN)||maxN<1||maxN>9)throw Error('use n from 1 to 9 for this small-instance replay');
  const pop=n=>{let a=0;while(n){n&=n-1;a++;}return a;};
  const check=(v,s)=>{if(!v)throw Error(s);};
  function canonical(adj){
    const n=adj.length;
    let col=adj.map(pop);
    while(true){
      const sig=adj.map((mask,i)=>col[i]+':'+col.filter((_,k)=>mask>>k&1).sort((a,b)=>a-b).join(','));
      const labels=[...new Set(sig)].sort();
      const next=sig.map(s=>labels.indexOf(s));
      // Refinement retains the old colour, so unchanged class count implies stabilization.
      if(new Set(col).size===labels.length){col=next;break;}
      col=next;
    }
    const target=[...col].sort((a,b)=>a-b);
    let best=Infinity;const order=[];
    function search(left,key){
      if(!left){best=Math.min(best,key);return;}
      const used=[];
      for(let i=0;i<n;i++)if((left>>i&1)&&col[i]===target[order.length]){
        if(used.some(j=>((adj[i]^adj[j])&~((1<<i)|(1<<j)))===0))continue;
        used.push(i);
        let k=key;for(const j of order)k=2*k+(adj[i]>>j&1);
        order.push(i);search(left^(1<<i),k);order.pop();
      }
    }
    search((1<<n)-1,0);return best;
  }
  function nextLevel(prev,n){
    const out=new Map();
    for(const a of prev)for(let mask=0;mask<(1<<(n-1));mask++){
      if(a.some((row,i)=>(mask>>i&1)&&(row&mask)))continue;
      const graph=a.map((row,i)=>row+((mask>>i&1)<<(n-1)));graph.push(mask);
      const key=canonical(graph);if(!out.has(key))out.set(key,graph);
    }
    return [...out.values()];
  }
  function extraEdges(a){
    const n=a.length,sorted=[...Array(n).keys()].sort((i,j)=>pop(a[j])-pop(a[i]));
    const labels=Array(n).fill(-1);
    let best=a.reduce((x,r)=>x+pop(r),0)/2;
    function go(k,err){
      if(err>=best)return;
      if(k===n){best=err;return;}
      const v=sorted[k],choices=[];
      for(let c=0;c<(k===0?1:5);c++){
        let pain=err;
        for(let j=0;j<k;j++){
          const u=sorted[j],d=(c-labels[u]+5)%5;
          if((a[v]>>u&1)&&d!==1&&d!==4)pain++;
        }
        choices.push([pain,c]);
      }
      choices.sort((x,y)=>x[0]-y[0]);
      for(const [pain,c] of choices){if(pain>=best)break;labels[v]=c;go(k+1,pain);}
      labels[v]=-1;
    }
    go(0,0);return best;
  }
  function half(a){
    const n=a.length,k=Math.floor(n/2);
    let best=Infinity;
    for(let mask=0;mask<(1<<n);mask++)if(pop(mask)===k){
      let twice=0,term=Infinity;
      for(let i=0;i<n;i++){
        const internal=pop(a[i]&mask);
        if(mask>>i&1)twice+=internal;else term=Math.min(term,internal);
      }
      best=Math.min(best,twice+(n%2?term:0));
    }
    return best; // denominator 2n^2
  }
  let graphs=[[]];const results=[];
  for(let n=1;n<=maxN;n++){
    graphs=nextLevel(graphs,n);
    let min=Infinity,nonMappable=0,positiveHalf=0,minimizers=0,largestRequiredDeletions=0;
    // Common denominator 30,000,000 n^2 for D, beta, b=99/10^7, tau=10^-6.
    const den=30000000*n*n;
    for(const a of graphs){
      const removed=extraEdges(a),bn=half(a);
      const dn=a.reduce((s,row)=>s+Math.max(0,n-3*pop(row)),0);
      if(removed>0)nonMappable++;
      if(bn>0)positiveHalf++;
      largestRequiredDeletions=Math.max(largestRequiredDeletions,removed);
      const j=10000000*dn+Math.max(0,599703*n*n-15000000*bn)+Math.max(0,30*n*n-30000000*removed);
      if(j<min){min=j;minimizers=1;}else if(j===min)minimizers++;
    }
    const gcd=(a,b)=>b===0?a:gcd(b,a%b),d=gcd(min,den);
    results.push({n,unlabelled:graphs.length,positiveHalf,nonMappable,largestRequiredDeletions,
      minimizers,hNumerator:min/d,hDenominator:den/d});
  }
  if(maxN>=5)check(results[4].hNumerator===1&&results[4].hDenominator===1000000,'balanced pentagon');
  if(maxN>=8)check(results[7].nonMappable>0,'genuine finite deletion');
  return results;
}
const result=run(typeof process==='undefined'?8:Number(process.argv[2]??8));
console.log(JSON.stringify(result,null,2));
