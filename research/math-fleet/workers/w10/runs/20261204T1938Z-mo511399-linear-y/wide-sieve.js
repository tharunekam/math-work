
function sieveWindow(candidate,N,firstMax,a){
 const composite=new Uint8Array(a*N+2),primes=[],indices=new Map();
 for(let p=2;p<composite.length;p++)if(!composite[p]){indices.set(p,primes.length);primes.push(p);for(let k=p*p;k<composite.length;k+=p)composite[k]=1;}
 const shift=BigInt(primes.filter(p=>p<=N).length);
 function mask(n){let m=0n;for(const p of primes){if(p*p>n)break;let odd=false;while(n%p===0){n/=p;odd=!odd;}if(odd)m^=1n<<BigInt(indices.get(p));}if(n>1)m^=1n<<BigInt(indices.get(n));return m;}
 const mm=Array.from({length:N+1},(_,x)=>x?mask(x)^(mask(1+a*x)<<shift):0n),left=new Map();
 let leftTriples=0;
 for(let x=1;x<=firstMax;x++)for(let y=x+1;y<N;y++)for(let z=y+1;z<=N;z++){
  const key=(mm[x]^mm[y]^mm[z]).toString(16);if(!left.has(key))left.set(key,[]);left.get(key).push([x,y,z]);leftTriples++;
 }
 let candidates=0,split=0;const hits=[],near=[];
 for(let x=4;x<=N-2;x++)for(let y=x+1;y<N;y++)for(let z=y+1;z<=N;z++){
  const rows=left.get((mm[x]^mm[y]^mm[z]).toString(16));if(!rows)continue;
  for(const row of rows){if(row[2]>=x)continue;candidates++;const r=candidate(row.concat(x,y,z),a);split+=r.split;hits.push(...r.hits);near.push(...r.near);}
 }
 return {N,firstMax,leastSlope:a,leftTriples,sixSets:candidates,signBranches:4*candidates,split,hits,near};
}
return sieveWindow;