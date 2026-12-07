function frequencies(x) {
  const primes = [2,3,5,7,11,13,17,19].filter(q => q<=x);
  const P = primes.reduce((a,p) => a*p,1);
  const phi = primes.reduce((a,p) => a*(p-1),1);
  const isUnit = new Uint8Array(P).fill(1);
  for (const p of primes) for (let i=0;i<P;i+=p) isUnit[i]=0;
  // Independent enumeration from the Chinese-remainder lift at each new prime.
  let oldP=1, lifts=new Uint32Array([0]);
  for (const p of primes) {
    const next=new Uint32Array(lifts.length*(p-1));
    let j=0;
    for (let k=0;k<p;k++) for (const r of lifts) {
      const n=k*oldP+r;
      if (n%p) next[j++]=n;
    }
    if(j!==next.length) throw Error('CRT count');
    oldP*=p; lifts=next;
  }
  let k=0;
  for(let n=0;n<P;n++) if(isUnit[n] && lifts[k++]!==n) throw Error('unit lifts');
  if(k!==phi || lifts.length!==phi) throw Error('inconsistent totient');
  const rows=new Map();
  for(let i=0;i<phi;i++) {
    const n=lifts[i], m=i+1<phi?lifts[i+1]:P+lifts[0], g=m-n;
    const row=rows.get(g)||{g,count:0,first:n,last:n,largest:0,allStartsSum:0};
    if(row.count) row.largest=Math.max(row.largest,n-row.last);
    row.count++;
    row.last=n;
    row.allStartsSum+=n;
    rows.set(g,row);
  }
  for(const r of rows.values()) r.largest=Math.max(r.largest,P+r.first-r.last);
  // Build the spatial occurrence masks independently, by testing endpoints
  // and the absence of every interior unit; check the max wait in one full orbit.
  for(const r of rows.values()) {
    let n=0,first=-1,last=-1,largest=0,sum=0;
    for(let j=1;j<P;j+=2) {
      if(!isUnit[j] || !isUnit[(j+r.g)%P]) continue;
      let hit=false;
      for(let h=2;h<r.g;h+=2) if(isUnit[(j+h)%P]){hit=true;break;}
      if(hit) continue;
      if(first<0) first=j; else largest=Math.max(largest,j-last);
      last=j;sum+=j;n++;
    }
    largest=Math.max(largest,P+first-last);
    if(n!==r.count || sum!==r.allStartsSum || largest!==r.largest) throw Error('wait mask');
  }
  if([...rows.values()].reduce((s,r)=>s+r.g*r.count,0)!==P) throw Error('gap identities');
  return {x,P,phi,gaps:[...rows.values()].sort((a,b)=>a.g-b.g).map(({g,count,largest})=>({g,count,maximumWaitingLength:largest}))};
}
function report(){return [7,11,13,17,19].map(frequencies);}
console.log(JSON.stringify(report(),null,2));
