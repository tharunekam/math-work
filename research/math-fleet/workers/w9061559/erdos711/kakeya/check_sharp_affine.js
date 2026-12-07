const tests = [[2,2,3],[3,4,5],[5,6,7],[7,10,11],[11,14,13],[13,22,17]];
const primes=[2,3,5,7,11,13];
const pop=n=>{let count=0;for(;n;n&=n-1)count++;return count;};
const receipts=[];
for(const [n,H,q] of tests){
  const bands=primes.filter(x=>2*x>n&&x<=n); const S=bands.reduce((a,b)=>a+b);
  const ks=[Math.ceil(2*H/n),Math.ceil((H+q)/bands[0])]; const mask=(1<<q)-1;
  let cases=0;
  for(let aset=0;aset<=mask;aset++){
    const a=pop(aset);
    for(let policy=0;policy<2;policy++){
      let D=0;
      for(let d=1;d<=n;d++){
        let starts=aset;
        for(let t=1;t<ks[policy]&&starts;t++){
          const u=t*d%q;
          starts&= (aset>>>u) | ((aset<<((q-u)%q))&mask);
        }
        D+=(starts!==0);
      }
      const lhs=policy===0?D*S:q*D*bands.length;
      if(lhs>(q-1)*H*a) throw new Error(JSON.stringify({n,H,q,policy,aset,D,a,lhs}));
      cases++;
    }
  }
  receipts.push({n,H,q,kWeighted:ks[0],kDeterministic:ks[1],primeBand:bands,tests:cases});
}
console.log(JSON.stringify(receipts, null, 2));
