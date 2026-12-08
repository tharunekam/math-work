function exactWindow(low,high) {
  if(!Number.isSafeInteger(low)||!Number.isSafeInteger(high)||low<5||high<low||high>4000000000000||high-low>5000000)throw Error("invalid bounded integer interval");
  const root=Math.floor(Math.sqrt(high))+1, table=new Uint8Array(root+1);table.fill(1,2);
  for(let d=2;d*d<=root;d++)if(table[d])for(let k=d*d;k<=root;k+=d)table[k]=0;
  const primes=[];for(let p=3;p<=root;p+=2)if(table[p])primes.push(p);
  function divisor(x){if(x<3||x%2===0)throw Error("bad prime argument");for(const p of primes){if(p*p>x)break;if(x%p===0)return p}return 0}
  const f=[0,1];while(f.at(-1)<=high)f.push(f.at(-1)+f.at(-2));
  const shifts=new Map();for(let t=2;f[t]*f[t]<=high-4;t++)for(let s=2;f[s]+f[t]*f[t]<=high-3;s++){
    if(f[s]%2===0&&f[t]%2===0)continue;const u=f[s]+f[t]*f[t];if(!shifts.has(u))shifts.set(u,[s,t])}
  const offsets=[...shifts.keys()].sort((a,b)=>b-a), intervals=[];
  for(const u of offsets){let lo=Math.max(3,low-u),hi=high-u;if(lo%2===0)lo++;if(hi%2===0)hi--;if(hi<lo)continue;
    let last=intervals.at(-1);if(!last||lo>last.hi+2)intervals.push({lo,hi,offsets:[u]});else{last.hi=Math.max(last.hi,hi);last.offsets.push(u)}}
  const counts=new Uint16Array(high-low+1);
  let sievePositions=0;
  for(const interval of intervals){
    const {lo,hi}=interval, size=(hi-lo)/2+1, sieve=new Uint8Array(size);sieve.fill(1);sievePositions+=size;
    for(const p of primes){if(p*p>hi)break;let a=Math.max(p*p,Math.ceil(lo/p)*p);if(a%2===0)a+=p;
      for(let i=(a-lo)/2;i<size;i+=p)sieve[i]=0}
    for(const u of interval.offsets){let n=Math.max(low,u+3);if((n-u)%2===0)n++;let i=(n-u-lo)/2;
      for(let j=n-low;j<counts.length;j+=2,i++)counts[j]+=sieve[i]}
  }
  function evidence(n){const positive=[],negative=[];for(const u of [...offsets].reverse()){
    const p=n-u;if(p<3||p%2===0)continue;const l=divisor(p);
    if(l){if(l<=1||l>=p||p%l!==0)throw Error("bad divisor");negative.push([u,l])}
    else{const [s,t]=shifts.get(u);if(f[s]+f[t]**2!==u||(!((f[s]%2)||(f[t]%2))))throw Error("bad witness");positive.push({p,s,t,u})}}
    if(positive.length!==counts[n-low])throw Error("independent count mismatch");return {n,positive,negative}}
  const parities=[0,1].map(parity=>{const hist={};let min=Infinity,max=-1,firstMin,firstMax,count=0,sum=0;
    for(let i=(parity+2-low%2)%2;i<counts.length;i+=2){const c=counts[i];hist[c]=(hist[c]||0)+1;
      count++;sum+=c;if(c<min){min=c;firstMin=low+i}if(c>max){max=c;firstMax=low+i}}
    return count?{parity,count,total_distinct_representations:sum,histogram:hist,minimum:min,maximum:max,first_minimum:evidence(firstMin),first_maximum:evidence(firstMax)}:{parity,count:0}});
  if(parities[0].count+parities[1].count!==high-low+1)throw Error("incorrect coverage");
  return {low,high,total:high-low+1,merged_odd_intervals:intervals.length,odd_sieve_positions:sievePositions,distinct_admissible_shifts:offsets.length,parities};
}

module.exports={exactWindow};
if(require.main===module){const [low,high]=process.argv.slice(2).map(Number);console.log(JSON.stringify(exactWindow(low,high)));}
