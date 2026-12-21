function independentAudit(limit) {
  const primes = [];
  for(let n=2;n*n<=limit;n++) {
    let prime=true;
    for(const q of primes) {if(q*q>n) break; if(n%q===0) { prime=false;break; }}
    if(prime) primes.push(n);
  }
  function residues(x,m) {
    let state = new Uint8Array(m); state[1%m]=1;
    function extend(p) {
      const current = new Uint8Array(m);
      let power=1;
      do {
        for(let a=0;a<m;a++) if(state[a]) current[a*power%m]=1;
        if(x%p) break;
        x/=p;
        power=power*(p%m)%m;
      } while(true);
      state=current;
    }
    for(const p of primes) {
      if(p*p>x) break;
      if(x%p===0) extend(p);
    }
    if(x>1) extend(x);
    return state;
  }
  const hist=[{},{}],bad=[[],[]];let cnt=0,scanned=0;
  for(let start=0;start<=limit;start+=1000000) {
    const high=Math.min(start+1000000,limit+1),composite=new Uint8Array(high-start);
    for(const q of primes) {
      if(q*q>=high) break;
      for(let z=Math.max(q*q,Math.ceil(start/q)*q);z<high;z+=q) composite[z-start]=1;
    }
    for(let n=Math.max(start,2);n<high;n++) {
      if(composite[n-start]) continue;
      cnt++;
      const best=[0,0];
      for(let m=5-n%5;m<=Math.min(2*n,49)&&(!best[0]||!best[1]);m+=5) {
        scanned++;
        const st=residues((n+m)/5,m);
        for(let a=0;a<m;a++) if(st[a]) {
          if(!best[0]&&st[(m-a)%m]) best[0]=m;
          if(!best[1]&&st[(m-(n%m)*a%m)%m]) best[1]=m;
        }
      }
      for(let j=0;j<2;j++) {
        if(best[j]) hist[j][best[j]]=(hist[j][best[j]]||0)+1;
        else { if(n!==2&&n!==5) throw Error("uncertified "+n+" "+j);bad[j].push(n); }
      }
    }
  }
  return {limit,primes:cnt,testedOffsets:scanned,histogram:hist,negative:bad};
}
console.log(JSON.stringify(independentAudit(100000000),null,2));
