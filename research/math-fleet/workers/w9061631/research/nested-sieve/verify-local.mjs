function verifyLocalSieve(){
  const N=1000000,composite=new Uint8Array(N+1);
  for(let p=2;p*p<=N;p++)if(!composite[p])for(let t=p*p;t<=N;t+=p)composite[t]=1;
  function inv(s,q){let a=s,b=q,x=1,y=0;while(b){const k=Math.floor(a/b);[a,b]=[b,a%b];[x,y]=[y,x-k*y]}return(x%q+q)%q}
  const rows=[];
  for(const S of [1,2,4,8,16,32,64,100,128]){
    let inspected=0,active=0,rootCount=0,witnessChecks=0,largestAtPrime=0;
    for(let q=Math.max(2,5*S*S+1);q<=N;q++){if(composite[q])continue;inspected++;if((q+1)%5)continue;const roots=new Set();let dcount=0;
      for(let s=1;s<=S;s++)if((q+1)%(5*s)===0){dcount++;const v=(q+1)/(5*s),first=(q-inv(s,q))%q,second=(q-(5*s)%q)%q;
        for(const [r,u] of [[first,s],[second,v]]){if(roots.has(r))throw Error('Root collision');roots.add(r);
          for(const k of [0,1,7,23]){const n=r+k*q;if((u*n+1)%q || (q+1)%(5*u))throw Error('Registered witness failed');witnessChecks++}
        }
      }
      if(roots.size!==2*dcount)throw Error('Root count');
      if(dcount){active++;rootCount+=roots.size;largestAtPrime=Math.max(largestAtPrime,roots.size)}
    }
    rows.push({S,upperPrime:N,primesAboveFiveSquare:inspected,activePrimes:active,exactDistinctResidues:rootCount,registeredChecks:witnessChecks,maxResiduesAtOnePrime:largestAtPrime});
  }
  const boundary={q:19,S:4,firstMultiplier:1,secondMultiplier:4,residue:18};
  if((1*18+1)%19||(18+5*4)%19||(19+1)%(5*1)||(19+1)%(5*4))throw Error('Boundary example incorrect');
  return {rows,totalResidueCounts:rows.reduce((a,v)=>a+v.exactDistinctResidues,0),totalCheckedWitnesses:rows.reduce((a,v)=>a+v.registeredChecks,0),collisionBelowThreshold:boundary};
}
console.log(JSON.stringify(verifyLocalSieve(),null,2));
