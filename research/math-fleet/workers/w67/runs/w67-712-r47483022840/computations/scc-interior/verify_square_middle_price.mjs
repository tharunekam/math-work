function coverCheck() {
  let tested=0, impossible=0, withForbidden=0;
  const options=[[],[1],[2],[1,1],[1,3],[2,4],[1,2,3],[2,2,4],[1,3,5]];
  for(const P of options) for(const Q of options) {
    const w=[...P,...Q], n=w.length;
    for(let k=0;k<=20;k++) for(let forbidden=0;forbidden<1<<n;forbidden++) {
      const constraints=[];
      for(let i=0;i<P.length;i++)for(let j=0;j<Q.length;j++)if(P[i]*Q[j]>k) {
        constraints.push((1<<i)|(1<<(P.length+j)));
      }
      let brute=Infinity;
      for(let sel=0;sel<1<<n;sel++) if(!(sel&forbidden)&&constraints.every(e=>e&sel)) {
        const cost=w.reduce((a,b,i)=>a+((sel>>i&1)?b:0),0);
        brute=Math.min(brute,cost);
      }
      let sorted=Infinity;
      for(const lambda of [0,...P]) {
        let mask=0,cost=0;
        for(let i=0;i<n;i++) if(i<P.length ? w[i]>lambda : lambda*w[i]>k) {
          mask|=1<<i; cost+=w[i];
        }
        if(!(mask&forbidden)) sorted=Math.min(sorted,cost);
      }
      if(brute!==sorted)throw Error("threshold cover mismatch");
      tested++; if(brute===Infinity)impossible++; if(forbidden)withForbidden++;
    }
  }
  return {tested,impossible,withForbidden};
}
console.log(JSON.stringify(coverCheck(),null,2));
