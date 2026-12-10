function replayAll(data){
 const mod=(x,p)=>(x%p+p)%p,check=(x,s)=>{if(!x)throw Error(s)},sq=([x,y])=>x*x+y*y,gcd=(a,b)=>{while(b){let t=a%b;a=b;b=t}return a};
 let cases=[],pairs=0,primeChecks=0,pointChecks=0,eligibleTotal=0;
 for(const r of data){let primes=r.blocks.flat(),tgt=r.blocks.slice(0,-1).flat(),q=primes.reduce((a,p)=>a*BigInt(p),1n),Q=tgt.reduce((a,p)=>a*BigInt(p),1n);
  let roots=new Map();
  for(let p of primes){let x=1,y;for(;x*x<p;x++){y=Math.trunc(Math.sqrt(p-x*x));if(x*x+y*y===p)break}check(x*x+y*y===p,"split");let P=BigInt(p),u=1n;while(BigInt(x)*u%P!==1n)u++;roots.set(p,mod(BigInt(y)*u,P))}
  let A=r.points.map(p=>p.z.map(BigInt)),B=A.map(([x,y])=>[-x,-y]),n=A.length;
  check(n===r.n&&new Set([...A,...B].map(z=>z.join())).size===2*n,"disjoint");
  let X=A.reduce((m,z)=>sq(z)>m?sq(z):m,0n);check(X===BigInt(r.X)&&q===BigInt(r.q)&&Q===BigInt(r.Q)&&X<q*q,"radius");
  let T=A.map((z,i)=>r.blocks.map((bl,j)=>{let omitted=bl.map((p,k)=>mod(z[1]-roots.get(p)*z[0],BigInt(p))!==0n?k:-1).filter(k=>k>=0);pointChecks+=bl.length;check(omitted.length===1&&omitted[0]===r.points[i].t[j],"type");return omitted[0]}));
  for(const a of A)for(let p of tgt){check(mod(a[1]+roots.get(p)*a[0],BigInt(p))!==0n,"common opposite factor");pointChecks++}
  let K=new Set(),V=new Set(),F=new Set(),vToL=new Map(),lToV=new Map(),g=0n,eligible=0,minPin=n,maxPin=0;
  for(let i=0;i<n;i++){let pin=new Set();for(let j=0;j<n;j++){let d=[A[i][0]-B[j][0],A[i][1]-B[j][1]],L=sq(d),s=L.toString(),p=T[i].map((x,k)=>[Math.min(x,T[j][k]),Math.max(x,T[j][k])].join(":")).join("|"),fp=[];
   check(L>0n,"positive");pairs++;K.add(s);V.add(p);pin.add(s);g=gcd(g,L);
   for(let k=0;k<r.blocks.length;k++)for(let l=0;l<r.blocks[k].length;l++){let p=r.blocks[k][l],P=BigInt(p),omit=T[i][k]===l||T[j][k]===l;
    check((mod(d[1]-roots.get(p)*d[0],P)!==0n)===omit,"chosen coverage");if(!omit)check(L%P===0n,"divisor cover");
    if(k<r.blocks.length-1){let diag=T[i][k]===l&&T[j][k]===l;check((L%P!==0n)===diag,"signed all exact fingerprint");if(diag)fp.push(p);if(T[i][k]!==T[j][k]&&omit){check(L%P===0n,"erasure");eligible++}}
    primeChecks++;
   }
   F.add(fp.join(","));if(vToL.has(p))check(vToL.get(p)===s,"profile function");else vToL.set(p,s);
   if(!lToV.has(s))lToV.set(s,new Set());lToV.get(s).add(p);
  }minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,pin.size)}
  let maxProfiles=Math.max(...[...lToV.values()].map(x=>x.size));
  check(g===1n&&K.size===r.K&&V.size===r.profiles&&F.size===r.targetFingerprints&&eligible===r.eligible&&eligible===r.erased&&maxProfiles===r.maxProfilesPerLabel&&minPin===r.pinMin&&maxPin===r.pinMax,"summary");
  check(F.size===r.blocks.slice(0,-1).reduce((x,b)=>x*(b.length+1),1),"fingerprint product");check(V.size===r.blocks.reduce((x,b)=>x*b.length*(b.length+1)/2,1),"profile product");
  eligibleTotal+=eligible;cases.push({n,K:K.size,V:V.size,targetFingerprints:F.size,eligible,erased:eligible,primitive:true,maxProfiles,minPin,maxPin,X:X.toString(),q:q.toString()});
 }
 return {cases,pairs,primeChecks,pointChecks,eligibleTotal};
}
const fs=require('fs');
console.log(JSON.stringify(replayAll(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
