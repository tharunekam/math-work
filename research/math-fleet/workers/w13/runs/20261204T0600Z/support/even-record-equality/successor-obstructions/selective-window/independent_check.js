function replay() {
  let density=0, intervals=0, medium=0;
  function check(b) { if(!b) throw Error("replay failure"); }
  for (const ps of [[2,3],[2,3,5],[2,3,5,7],[2,3,5,7,11]]) {
    const Q=ps.reduce((x,p)=>x*p,1);
    // Coefficients of product((p-1)+x) and product((p-1)+2x).
    let un=[1n], til=[1n];
    for(const p of ps) {
      const next=a=>Array(a.length+1).fill(0n);
      const u=next(un), t=next(til);
      for(let k=0;k<un.length;k++){
        u[k]+=BigInt(p-1)*un[k]; u[k+1]+=un[k];
        t[k]+=BigInt(p-1)*til[k]; t[k+1]+=2n*til[k];
      }
      un=u; til=t;
    }
    const byCount=Array(ps.length+1).fill(0n), lists=Array.from({length:ps.length+1},()=>[]);
    for(let a=0;a<Q;a++){const k=ps.filter(p=>a%p===0).length;byCount[k]++;lists[k].push(a)}
    for(let k=0;k<un.length;k++){check(un[k]===byCount[k]);check(til[k]===un[k]*(2n**BigInt(k)));density++}
    // Count with quotient differences, without enumerating each shift.
    const floor=(a,b)=>a/b-(a%b<0n?1n:0n);
    // Only use nonnegative numerator below.
    for(let k=1;k<=ps.length;k++){
      const S=lists.slice(k).flat(), M=BigInt(S.length);
      for(const J of [Q-1,Q,2*Q+1,3*Q+17,11*Q+3]){
        for(const n0 of [0,1,Math.floor(Q/2),Q-1]){
          let K=0n;const prog=[];
          for(const a of S){
            const r=((n0-a)%Q+Q)%Q;
            const first=J+1+((r-J-1)%Q+Q)%Q;
            const N=first>2*J?0:Math.floor((2*J-first)/Q)+1;
            K+=BigInt(N);prog.push([first,N]);
          }
          const err=K*BigInt(Q)-BigInt(J)*M;
          check((err<0n?-err:err)<=M*BigInt(Q));intervals++;
          for(const p of [13,17,19,23,29,31]){
            for(const t of [2*J+1,2*J+123]){
              const n=BigInt(n0)+BigInt(Q)*BigInt(t);
              let H=0n;
              for(const [first,N] of prog){
                // Solve the progression congruence in one period.
                let idx=0;
                while((n-BigInt(first)-BigInt(idx*Q))%BigInt(p)!==0n)idx++;
                if(idx<N)H+=BigInt(1+Math.floor((N-1-idx)/p));
              }
              check(H*BigInt(p)>=K-M*BigInt(p));medium++;
            }
          }
        }
      }
    }
  }
  return {density_checks:density,interval_checks:intervals,prime_checks:medium};
}
text(replay());
