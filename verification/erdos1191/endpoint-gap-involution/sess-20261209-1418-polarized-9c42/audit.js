function audit() {
  let result={subsets:0,sidonSets:0,weightedBudgets:0,exactClassifications:0,participationBounds:0,longFlips:0,dyadicTransfers:0};
  const assert=(p,s)=>{if(!p)throw Error(s)};
  const L=14;
  const weights=[a=>1,a=>1+(a%3),a=>a<=1?4:a<=4?2:1];
  for(let mask=0;mask<(1<<L);mask++){
    result.subsets++;
    const A=Array.from({length:L},(_,i)=>i+1).filter(a=>mask&(1<<(a-1)));
    const gaps=new Map();let ok=true;
    for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++){
      const d=A[j]-A[i];if(gaps.has(d))ok=false;gaps.set(d,[A[i],A[j]]);
    }
    if(!ok)continue;result.sidonSets++;
    for(let H=2;H<=10;H++)for(const B of new Set([H,Math.min(H+1,L-1),Math.floor((H+L)/2)])){
      const P=A.filter(a=>a<=H);
      const R=A.filter(a=>a>B);
      const blocks=Array.from({length:Math.ceil((L-B)/H)},(_,i)=>R.filter(a=>Math.floor((a-B-1)/H)===i));
      const low=[];const high=[];
      for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++)low.push([P[i],P[j],P[j]-P[i]]);
      for(const r of blocks)for(let i=0;i<r.length;i++)for(let j=i+1;j<r.length;j++)high.push([r[i],r[j],r[j]-r[i]]);
      const n=R.length, sq=blocks.reduce((s,r)=>s+r.length*r.length,0);
      for(let K=1;K<=Math.min(H,4);K++)for(const w of weights){
        const q=Math.ceil((2*H-1)/(K+1)), W=P.reduce((s,a)=>s+w(a),0), W2=P.reduce((s,a)=>s+w(a)**2,0);
        const LK=low.filter(l=>l[2]<=K).reduce((s,l)=>s+w(l[0])*w(l[1]),0);
        let M=0,participating=0,flipped=new Set();
        for(const [a,b,d] of low){
          let deg=0;
          for(const [z,t,e] of high)if(Math.abs(d-e)>=1&&Math.abs(d-e)<=K){
            deg++; M+=w(a)*w(b);
            const p=z-a, r=t-b, key=[p,r].sort((x,y)=>x-y).join(",");
            assert(p>0&&r>0&&Math.abs(p-r)===Math.abs(d-e),"flip length");
            assert(gaps.get(p)?.[0]===a&&gaps.get(p)?.[1]===z&&gaps.get(r)?.[0]===b&&gaps.get(r)?.[1]===t,"flip endpoints");
            assert(!flipped.has(key),"flip injectivity");flipped.add(key);result.longFlips++;
          }
          assert(deg<=2*K,"degree");
          if(deg>0){
            participating+=w(a)*w(b);
            let N=1;while(N<b)N*=4;
            const t=Math.floor(Math.sqrt(Math.floor(N/a)));
            assert(b<=N&&N<4*b&&d<=N&&16*a*b*t*t>=N*N,"dyadic transfer");result.dyadicTransfers++;
          }
        }
        assert(M<=2*K*participating,"participation bound");result.participationBounds++;
        let E=0,sameP=0,sameR=0,sameDir=0,opp=0;
        for(const r of blocks){
          const sums=P.flatMap(p=>r.map(t=>[p,t,p+t]));
          assert(new Set(sums.map(s=>s[2])).size===sums.length,"sumset injectivity");
          for(let i=0;i<sums.length;i++)for(let j=i+1;j<sums.length;j++){
            const [p,t,x]=sums[i],[pp,tt,y]=sums[j];
            if(Math.abs(x-y)>K)continue;
            const weight=w(p)*w(pp); E+=weight;
            if(p===pp)sameP+=weight;
            else if(t===tt)sameR+=weight;
            else if((pp-p)*(tt-t)>0)sameDir+=weight;
            else opp+=weight;
          }
        }
        assert(E===sameP+sameR+sameDir+opp&&opp===M&&sameP<=K*W2&&sameR<=n*LK&&sameDir<=K*LK,"exact classification");result.exactClassifications++;
        assert(2*q*E>=W*W*sq-q*n*W2,"weighted cauchy");
        assert(2*q*(M+K*W2+(n+K)*LK)>=W*W*sq-q*n*W2,"mixed weighted budget");result.weightedBudgets++;
      }
    }
  }
  return result;
}
console.log(JSON.stringify(audit(),null,2));
