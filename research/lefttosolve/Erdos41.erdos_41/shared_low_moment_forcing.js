function checkSharedLowMoment() {
  const primes=[11,13,17,19,23,29,31,37,41,43,47,53,59,61], results=[];
  for(const p of primes) {
    const squares=new Set(Array.from({length:p},(_,t)=>t*t%p));
    const power=Array.from({length:p},(_,t)=>[t,t*t%p,t**3%p,t**4%p]);
    const mixed=[];
    for(const [w,u,c] of [[2,3,21],[3,2,6]]) {
      const seen=new Set();let collision=null;
      outer:for(let a=0;a<p;a++)for(let b=a;b<p;b++)for(let x=0;x<p;x++) {
        let key=0;
        for(let j=0;j<4;j++)key=key*p+(w*(power[a][j]+power[b][j])+u*power[x][j])%p;
        if(seen.has(key)){collision=[a,b,x];break outer}
        seen.add(key);
      }
      if(Boolean(collision)!==squares.has(c%p))throw Error('sharpness at '+[p,w,u]);
      mixed.push({weights:[w,w,u],collision:!!collision,visited:seen.size});
    }
    if(squares.has(21%p)||squares.has(6%p)){results.push({p,mixed});continue}
    const F=[0,1,4,13,32], n=7, V=F.at(-1),Q=10*p,L=16*(V+p+1),M=12*L;
    const A=F.slice();
    for(let t=0;t<p;t++){const U=L+power[t][3]+M*(power[t][2]+Q*power[t][1]+Q**2*t);A.push(n+2*U,n+3*U)}
    const sums=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++) {
      const s=A[i]+A[j]+A[k];if(sums.has(s))throw Error('integer collision '+[p,i,j,k,s]);sums.add(s);
    }
    results.push({p,mixed,total_sites:A.length,triple_sums:sums.size,height:Math.max(...A)});
  }
  return results;
}
console.log(JSON.stringify(checkSharedLowMoment(),null,2));
