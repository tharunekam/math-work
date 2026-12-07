function prime(n) {
  for (let d=2; d*d<=n; d++) if (n%d===0) return false;
  return n>=2;
}
function census() {
  const rows=["x,Q,phi,r,maxGap,D,occurrences,first"];
  const primes=[];
  let Q=1, phi=1;
  for (let p=2; p<=23; p++) {
    if (!prime(p)) continue;
    primes.push(p); Q*=p; phi*=p-1;
    const byX=[];
    for (let x=p; x===p || !prime(x); x++) {
      let r=1;
      for(let q=x+1;q<=2*x;q++) if(prime(q)) r++;
      byX.push([x,r]);
    }
    const ranks=Array.from(new Set([1,...byX.map(v=>v[1])]));
    const highest=Math.max(...ranks), history=new Float64Array(highest), first=[];
    let n=0;
    const best=ranks.map(()=>[0,0,0]);
    function record(v) {
      for (let i=0;i<ranks.length;i++) {
        const r=ranks[i]; if (n<r) continue;
        const a=history[(n-r)%highest]; if(a>=Q)continue;
        const span=v-a,b=best[i];
        if(span>b[0]) { b[0]=span; b[1]=1; b[2]=a; }
        else if(span===b[0])b[1]++;
      }
      if(first.length<highest && v<Q)first.push(v);
      history[n%highest]=v;n++;
    }
    const block=new Uint8Array(65536);
    for(let low=0;low<Q;low+=block.length) {
      const end=Math.min(Q-low,block.length); block.fill(1,0,end);
      for(const q of primes)for(let i=(q-low%q)%q;i<end;i+=q)block[i]=0;
      for(let i=0;i<end;i++)if(block[i])record(low+i);
    }
    if(n!==phi)throw Error("independent totient check failed");
    for(let i=0;i<highest;i++)record(first[i%phi]+(1+Math.floor(i/phi))*Q);
    for(const [x,r] of byX)rows.push([x,Q,phi,r,best[0][0],...best[ranks.indexOf(r)]].join(","));
  }
  return rows.join("\n")+"\n";
}

process.stdout.write(census());
