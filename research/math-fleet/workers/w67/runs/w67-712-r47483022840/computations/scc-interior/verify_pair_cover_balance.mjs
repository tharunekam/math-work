function verifyPairCover(){
 const sum=(v)=>v.reduce((s,x)=>s+x,0n),max=(x,y)=>x>y?x:y,abs=x=>x<0n?-x:x;
 let graphs=0,eligiblePairs=0,positivePrices=0,totalSquares=0,strictAggregate=0,dominatedPairs=0,twinPairs=0;
 for(const [n,m]of [[2,2],[2,3],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(let tr=0;tr<4;tr++){
  const N=n+m,t=BigInt(3+tr),p=Array.from({length:N},(_,i)=>BigInt(1+(mask+tr*(i+3)+3*i*i)%6));
  const edge=(i,j)=>i<n&&j>=n?Boolean(mask&(1<<(m*i+j-n))):j<n&&i>=n?!edge(j,i):false;
  const U=p.map((_,i)=>sum(p.map((w,j)=>edge(i,j)?w:0n))),r=U.map(x=>max(0n,t-x));
  const missing=new Map();let cycleCount=0;
  for(let i=0;i<n;i++)for(let k=i+1;k<n;k++)for(let j=n;j<N;j++)for(let h=j+1;h<N;h++){
   let cycle=edge(i,j)&&edge(j,k)&&edge(k,h)&&edge(h,i)?[i,j,k,h]:edge(i,h)&&edge(h,k)&&edge(k,j)&&edge(j,i)?[i,h,k,j]:null;
   if(!cycle)continue;cycleCount++;const pick=(mask+tr+j+2*i+3*k+h)%4,path=[cycle[pick],cycle[(pick+1)%4],cycle[(pick+2)%4]];missing.set(path.join(","),path);
  }
  const out=Array.from({length:m},(_,i)=>i+n).filter(i=>r[i]>0n),A=sum(p.slice(0,n)),isDominated=p.slice(0,n).every((_,k)=>out.some(i=>edge(i,k)));
  const slack=BigInt(out.length)*t-sum(out.map(i=>r[i]))-A;
  const facesA=[...missing.values()].filter(([s])=>s<n);
  const right=16n*sum(facesA.map(([s,b,tgt])=>p[s]*p[b]*p[tgt]*(t+max(0n,U[tgt]-t))));
  let left=0n;
  for(let i=n;i<N;i++)for(let j=i+1;j<N;j++){
   let x=0n,y=0n,hx=0n,hy=0n,o=0n;
   for(let a=0;a<n;a++){
    if(edge(i,a)&&edge(j,a))o+=p[a];
    if(edge(i,a)&&edge(a,j)){x+=p[a];if(missing.has([i,a,j].join(",")))hx+=p[a];}
    if(edge(j,a)&&edge(a,i)){y+=p[a];if(missing.has([j,a,i].join(",")))hy+=p[a];}
   }
   const s=x+y,d=abs(x-y),uncovered=(x-hx)*(y-hy);
   if(d!==abs(U[i]-U[j]))throw Error("Two-path difference failed");
   if(isDominated&&out.includes(i)&&out.includes(j)){
    if(o>slack||s<2n*t-r[i]-r[j]-2n*slack||s<2n*A-2n*BigInt(out.length)*t+2n*t+r[i]+r[j])throw Error("Dominating spread failed");
    dominatedPairs++;
   }
   if(8n*(hx+hy)>3n*s)continue;eligiblePairs++;
   const score=(s+d)*max(0n,s-4n*d);
   if(score>16n*uncovered)throw Error("Pair rectangle price failed");
   if(score>0n)positivePrices++;
   if(facesA.length===0&&d===0n){if(s!==0n)throw Error("Equal-outdegree twins failed");twinPairs++;}
   left+=p[i]*p[j]*score;
  }
  if(left>right)throw Error("Weighted pair charging failed");
  if(left<right)strictAggregate++;graphs++;totalSquares+=cycleCount;
 }
 return {status:"EXACT_PAIR_HESSIAN_COVER_DIAGNOSTIC",graphs,square_occurrences:totalSquares,eligible_pair_instances:eligiblePairs,positive_individual_prices:positivePrices,strict_aggregate_bounds:strictAggregate,active_domination_pair_instances:dominatedPairs,checked_equal_degree_twin_pairs:twinPairs};
}

console.log(JSON.stringify(verifyPairCover(),null,2));
