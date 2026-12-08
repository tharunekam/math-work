"use strict";
function replay(){
  const choose=(n,k)=>{if(k<0||k>n)return 0n;let b=1n;for(let i=1;i<=Math.min(k,n-k);i++)b=b*BigInt(n-i+1)/BigInt(i);return b};
  const check=(c,m)=>{if(!c)throw Error(m)};
  let graphs=0,eligible=0,positiveSlack=0,pairs=0,scalarChecks=0,exactBounds=0,improved=0;
  const tests=[];
  for(const p of [5,13,17,29,37,41,53,73,89,97,109,113,137,149,157,173,193,229,233,241,257]){
    const squares=new Set();for(let j=1;j<p;j++)squares.add(j*j%p);
    for(let deleted=0;deleted<=Math.min(3,p-4);deleted++){
      const n=p-deleted,d=n-2,a=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0:squares.has((i-j+p)%p)?1:-1));
      const q=a.map(row=>row.reduce((x,y)=>x+y,0)),Q=q.reduce((x,y)=>x+y*y,0);
      const hmat=Array.from({length:n},()=>Array(n).fill(0));let T=0;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){let h=0,c=0;for(let v=0;v<n;v++)if(v!==i&&v!==j){if(a[i][v]===a[j][v])h++;if(a[i][v]===a[i][j]&&a[j][v]===a[i][j])c++}hmat[i][j]=hmat[j][i]=h;T=Math.max(T,c)}
      const s=4*T+5-n;check(s>=0&&3*Q<=n*(n-1)*s,"energy");
      graphs++;
      let local=0;
      for(let k=1;k<=Math.min(12,d);k++){
        if(16*k*k*s>n)continue;
        eligible++;local++;if(s>0)positiveSlack++;
        const G=q.map((_,i)=>i).filter(i=>4*k*Math.abs(q[i])<=d),g=G.length,b=n-g,L=2n**BigInt(k),D=BigInt(d),K=BigInt(k);
        check(3*b*n<=64*k*k*s*n,"bad count");
        let Vnum=(L-1n)*BigInt(g)*choose(n-1,k);
        let sumZ=0n,sumZ2=0n;
        const coeff=choose(d,k);
        for(const i of G)for(const j of G)if(i!==j){
          const H=hmat[i][j],z=BigInt(s-a[i][j]*(q[i]+q[j]));
          check(2*H<=d+Number(z),"agreement");
          check(K*z<=D&&K*z>=-D,"bounded Taylor");
          // (1+z/d)^k <= 1+k z/d+k² z²/d², exactly.
          const rhs=D*D+K*z*D+K*K*z*z;
          check((D+z)**K*D*D<=rhs*D**K,"polynomial majorant");
          const pair=L*choose(H,k)-coeff;
          Vnum+=pair;sumZ+=z;sumZ2+=z*z;pairs++;scalarChecks++;
        }
        // Exact ordered-pair cancellation, rather than a bound via max degree.
        let signed=0n;for(const i of G){let qg=0;for(const j of G)qg+=a[i][j];signed+=BigInt(-2*q[i]*qg)}
        check(sumZ===BigInt(g*(g-1)*s)+signed,"signed cancellation");
        check(sumZ2<=BigInt(2*n*(n-1)*s*s+8*(n-1)*Q),"square average");
        check(Vnum>=0n,"variance positivity");
        const Vden=choose(n,k), bound=(L-1n)*BigInt(n)+30n*K*K*BigInt(s*n);
        check(Vnum<=bound*Vden,"averaged variance bound");exactBounds++;
        if(s>0&&k>=2)improved++;
      }
      tests.push({p,deleted,n,T,s,Q,eligible_anchor_sizes:local});
    }
  }
  return {graphs,eligible,positiveSlack,pairs,scalarChecks,exactBounds,positive_slack_growing_anchor_cases:improved,failures:0,tests};
}
console.log(JSON.stringify(replay(), null, 2));
