/** Return exact inclusive pi and the odd-residue count Fc at each requested endpoint.
 * Sieve values from their first multiple. Restore the individual primes only
 * for the prime-count pass. The integer 1 is an Fc survivor. */
export function differentialRanks(endpoints, cutoff, span=262144) {
  const points=[...new Set(endpoints)].sort((a,b)=>a-b),limit=points.at(-1);
  const root=Math.floor(Math.sqrt(limit)),ps=[];
  for(let p=2;p<=Math.max(root,cutoff);p++){
    let prime=true;for(const q of ps){if(q*q>p)break;if(p%q===0){prime=false;break;}}
    if(prime)ps.push(p);
  }
  const answer=new Map(),total=Math.floor((limit+1)/2);
  let oddSurvivors=0,primes=1,cursor=0;
  for(let start=0;start<total;start+=span){
    const len=Math.min(span,total-start),first=2*start+1,last=first+2*len-2;
    const flag=new Uint8Array(len).fill(1);
    function cross(p,lo){
      let n=Math.ceil(Math.max(first,lo)/p)*p;
      if(!(n%2))n+=p;
      for(let i=(n-first)/2;i<len;i+=p)flag[i]=0;
    }
    let stop=cursor;
    while(stop<points.length && Math.floor((points[stop]+1)/2)<=start+len)stop++;
    for(const p of ps){if(p>=cutoff)break;if(p>2)cross(p,p);}
    let prev=0,fc=oddSurvivors;
    for(let j=cursor;j<stop;j++){
      const n=Math.floor((points[j]+1)/2)-start;
      for(;prev<n;prev++)fc+=flag[prev];
      answer.set(points[j],{fc});
    }
    for(;prev<len;prev++)fc+=flag[prev];oddSurvivors=fc;
    if(!start)flag[0]=0;
    for(const p of ps){if(p>=cutoff)break;if(p>2&&p>=first&&p<=last)flag[(p-first)/2]=1;}
    for(const p of ps){if(p<cutoff||p===2)continue;if(p*p>last)break;cross(p,p*p);}
    let pi=primes;prev=0;
    for(let j=cursor;j<stop;j++){
      const n=Math.floor((points[j]+1)/2)-start;
      for(;prev<n;prev++)pi+=flag[prev];
      answer.get(points[j]).pi=pi-(points[j]<2?1:0);
    }
    for(;prev<len;prev++)pi+=flag[prev];primes=pi;cursor=stop;
  }
  return answer;
}