function smallestWitnesses(lo,hi) {
  const primes=[];for(let p=3;p<2223;p+=2){let ok=true;for(let d=3;d*d<=p;d+=2)if(p%d===0){ok=false;break;}if(ok)primes.push(p);}
  const ban=primes.filter(p=>p!==223);
  const excluded=new Set([12,14,15,16,18]);
  const chunk=65536,samples=[],summary={indices:0,sieved:0,tested:0,comparisons:0,possible:[]};
  function egcd(a,b){let r0=a,r=b,u0=1,u=0;while(r){const q=Math.floor(r0/r);[r0,r]=[r,r0-q*r];[u0,u]=[u,u0-q*u];}return u0;}
  const pfilters=primes.filter(p=>p!==3).map(p=>({p,r:((p-egcd(3072%p,p))%p+p)%p}));
  const wfilters=ban.filter(p=>p!==3).map(p=>({p,r:((p-egcd(1536%p,p))%p+p)%p}));
  const all=[...pfilters,...wfilters];
  const first=Math.max(1,Math.ceil((lo-1)/3072)),last=Math.floor((hi-1)/3072);
  for(let start=first;start<=last;start+=chunk){
    const count=Math.min(chunk,last-start+1),flag=new Uint8Array(count);
    summary.indices+=count;
    for(const {p,r} of all){let d=(r-start%p+p)%p;for(;d<count;d+=p)flag[d]=1;}
    for(let i=0;i<count;i++){if(flag[i]){summary.sieved++;continue;}const q=3072*(start+i)+1,n=BigInt(q);let x=10321n%n,t=0;summary.tested++;let bound=0; for(let y=q-1;y>=2;y=Math.floor(y/2))bound++;
      while(t<bound){if(t>=9&&!excluded.has(t)){summary.comparisons++;if(x===n-1n)summary.possible.push([q,t]);}if(x===1n)break;x=x*x%n;t++;}
    }
  }
  return summary;
}

// Disjoint ranges cover every integer from 2 through 2^40−1.
const intervals=[[2,4294967295],[4294967296,141733920767],[141733920768,279172874239],[279172874240,416611827711],[416611827712,554050781183],[554050781184,691489734655],[691489734656,828928688127],[828928688128,966367641599],[966367641600,1099511627775]];
for(const [lo,hi] of intervals) console.log(JSON.stringify({lo,hi,...smallestWitnesses(lo,hi)}));
