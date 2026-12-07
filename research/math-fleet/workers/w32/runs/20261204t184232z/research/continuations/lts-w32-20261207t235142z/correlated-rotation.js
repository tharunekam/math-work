function study(){
  const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], sub=([a,b],[c,d])=>[a-c,b-d], norm=([a,b])=>a*a+b*b, abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a}, key=z=>z.join(","), one=[1n,0n];
  function prime(n){if(n<2)return false;for(let k=2;k*k<=n;k++)if(n%k===0)return false;return true}
  function block(start){let out=[];for(let p=start;p<start+100000&&out.length<3;p++)if(p%4===1&&prime(p)){for(let a=1;a*a<p;a++){let b=Math.round(Math.sqrt(p-a*a));if(b>0&&a*a+b*b===p){out.push({p,pi:[BigInt(a),BigInt(b)]});break}}}return out}
  const blocks=[5,100,10000,1000000,100000000].map(block);
  function words(k){let list=[[]];for(let j=0;j<k;j++)list=list.flatMap(v=>[0,1,2].map(x=>v.concat(x)));return list}
  const configs=[];
  for(let k=1;k<=5;k++){
    const bs=blocks.slice(0,k), w=bs.flat().reduce((v,p)=>mul(v,p.pi),one), q=norm(w), ws=words(k);
    const a=ws.map(word=>bs.reduce((v,b,j)=>b.reduce((u,p,i)=>i===word[j]?u:mul(u,p.pi),v),one));
    for(const unit of [[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]]){
      const b=a.map(x=>mul(conj(x),unit)), A=a.map(x=>mul(conj(w),x)), B=b.map(x=>mul(w,x));
      if(new Set(A.map(key)).size!==A.length||new Set(B.map(key)).size!==B.length||B.some(x=>new Set(A.map(key)).has(key(x))))continue;
      const n=a.length,palette=new Set(), counts=Array(n*n).fill(0);let primitive=0n,checks=0,violations=0,pinCollisionPairs=0;
      let maxHeight=0n;
      for(const x of [...A,...B]) for(const y of x)if(abs(y)>maxHeight)maxHeight=abs(y);
      for(let i=0;i<n;i++){
        let map=new Map();
        for(let j=0;j<n;j++){
          let value=norm(sub(A[i],B[j]));palette.add(value.toString());primitive=gcd(primitive,value);
          for(let h=0;h<k;h++)for(let l=0;l<3;l++){
            const expect=l!==ws[i][h]||l!==ws[j][h];
            const has=value%BigInt(bs[h][l].p)===0n;checks++;if(expect!==has)violations++;
          }
          const prev=map.get(value.toString())||[];for(const l of prev){counts[l*n+j]++;pinCollisionPairs++}prev.push(j);map.set(value.toString(),prev)
        }
      }
      let da2=0n,db2=0n;
      for(let i=0;i<n;i++)for(let j=0;j<i;j++){let x=norm(sub(a[i],a[j])),y=norm(sub(b[i],b[j]));if(x>da2)da2=x;if(y>db2)db2=y}
      const maxRepeated=Math.max(...counts), diameterProductBelowQ=da2*db2<q*q;
      if(violations||primitive===0n||(diameterProductBelowQ&&maxRepeated>1))throw Error("failed assertion");
      configs.push({k,n,unit:key(unit),palette:palette.size,primitive:primitive.toString(),checks,pinCollisionPairs,maxRepeated,diameterProductBelowQ,da2:da2.toString(),db2:db2.toString(),q:q.toString(),maxPhysicalCoordinate:maxHeight.toString(),heightBelowPeriod:maxHeight<q,primes:bs.map(b=>b.map(p=>p.p)),w:key(w),a:a.map(key),b:b.map(key)});
    }
  }
  // Independent direct formula, not Gaussian multiply, verifies complete palettes and each pinned collision.
  for(const c of configs){
    const [v,u]=c.w.split(",").map(BigInt),A=c.a.map(s=>s.split(",").map(BigInt)),B=c.b.map(s=>s.split(",").map(BigInt));
    const palette=new Set();let hits=0;const pairCounts=new Map();
    for(const [ax,ay] of A){
      const rows=new Map();for(let j=0;j<B.length;j++){
        const [bx,by]=B[j];const dx=v*(ax-bx)+u*(ay+by),dy=v*(ay-by)-u*(ax+bx);
        const label=(dx*dx+dy*dy).toString();palette.add(label);
        for(const l of rows.get(label)||[]){hits++;const s=l+","+j;pairCounts.set(s,(pairCounts.get(s)||0)+1)}
        if(!rows.has(label))rows.set(label,[]);rows.get(label).push(j)
      }
    }
    if(palette.size!==c.palette||hits!==c.pinCollisionPairs||Math.max(0,...pairCounts.values())!==c.maxRepeated)throw Error("independent formula mismatch")
  }
  return {configs,summary:{cases:configs.length,mixedPairs:configs.reduce((s,c)=>s+c.n*c.n,0),primeChecks:configs.reduce((s,c)=>s+c.checks,0),pinCollisionPairs:configs.reduce((s,c)=>s+c.pinCollisionPairs,0)}}
}
console.log(JSON.stringify(study(),null,2));
