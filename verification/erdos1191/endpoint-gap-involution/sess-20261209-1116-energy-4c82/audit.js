function audit(){
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
  const Q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);const g=gcd(a,b);return [a/g,b/g]};
  const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
  const mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
  const le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
  const check=(ok,msg)=>{if(!ok)throw Error(msg)};
  const result={subsets:65536,sidon_sets:0,window_identities:0,window_cauchy:0,annular_energy:0,finite_hardy:0,full_budget:0,cardinality_budget:0,adjacency_budget:0,remote_nonfixed_budget:0};
  const partitions=[[1,4,8,12,16],[1,2,4,8,16],[2,3,5,9,16],[3,5,7,11,15],[1,16],[5,8,10,16],[1,3,6,9,12,15]];
  for(let mask=0;mask<65536;mask++){
    const A=[];for(let i=0;i<16;i++)if(mask&(1<<i))A.push(i+1);
    const gaps=new Map();let sidon=true;
    for(let i=0;i<A.length&&sidon;i++)for(let j=i+1;j<A.length;j++){let d=A[j]-A[i];if(gaps.has(d)){sidon=false;break}gaps.set(d,A[i])}
    if(!sidon)continue;result.sidon_sets++;
    const F=x=>A.filter(a=>a<=x).length;
    for(const xs of partitions){
      const a=xs[0],b=xs.at(-1),m=xs.length-1,ns=[],Ls=[];
      let E=Q(0),I=Q(0),lambda=Q(1),lmin=Infinity;
      for(let j=1;j<=m;j++){const x=xs[j-1],y=xs[j],L=y-x,n=F(y)-F(x);ns.push(n);Ls.push(L);lmin=Math.min(lmin,L);E=add(E,Q(n*n,L));I=add(I,Q(F(y)**2*L,x*y));if(le(lambda,Q(y,x)))lambda=Q(y,x)}
      const A0=Q(F(a)**2,a);
      check(le(I,add(mul(Q(2),A0),mul(Q(4),mul(lambda,E)))),"Hardy");result.finite_hardy++;
      for(let H=1;H<=12;H++){
        let D=Q(0),T0=0;
        for(let j=1;j<=m;j++){
          const x=xs[j-1],y=xs[j],L=Ls[j-1],n=ns[j-1],B=A.filter(z=>x<z&&z<=y);
          let s=0,sq=0,t=0;
          for(let z=x+2-H;z<=y;z++){const k=B.filter(v=>z<=v&&v<z+H).length;s+=k;sq+=k*k}
          for(let i=0;i<B.length;i++)for(let k=i+1;k<B.length;k++)t+=Math.max(0,H-(B[k]-B[i]));
          check(s===H*n&&sq===H*n+2*t,"window identity");result.window_identities++;
          check(H*H*n*n<=(L+H-1)*sq,"Cauchy");result.window_cauchy++;
          T0+=t;D=add(D,Q(n*n,L+H-1));
        }
        const L=Array.from(gaps.entries()).filter(([d,x])=>d<H&&a<x&&x<=b).map(([d])=>d).sort((x,y)=>x-y),T=L.reduce((s,d)=>s+H-d,0);
        check(T0<=T&&T<=H*(H-1)/2&&le(D,add(Q(F(b)-F(a),H),Q(2*T,H*H))),"annular energy");result.annular_energy++;
        const cap=mul(Q(lmin+H-1,lmin),add(Q(F(b)-F(a),H),Q(2*T,H*H)));
        check(le(I,add(mul(Q(2),A0),mul(Q(4),mul(lambda,cap)))),"full budget");result.full_budget++;
        check(T<=L.length*H-L.length*(L.length+1)/2,"cardinality");result.cardinality_budget++;
        for(let K=1;K<=4;K++){
          let near=0;for(let j=1;j<L.length;j++)if(L[j]-L[j-1]<=K)near++;
          check(near>=L.length-1-Math.floor(Math.max(0,H-2)/(K+1)),"adjacency");result.adjacency_budget++;
          const cutoff=Math.max(0,...Array.from({length:K},(_,i)=>gaps.get(i+1)||0));
          if(a>=cutoff){
            let fixed=0,nonfixed=0;
            for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){
              const d=L[i],h=L[j]-d;if(h>K)break;const x=gaps.get(d),y=gaps.get(d+h),u=x<y?y-x:x-y-h;
              if(u===d)fixed++;else nonfixed++;
            }
            check(fixed<=2*K*F(b+H)&&nonfixed>=near-2*K*F(b+H),"remote budget");result.remote_nonfixed_budget++;
          }
        }
      }
    }
  }
  return result;
}
console.log(JSON.stringify(audit(), null, 2));
