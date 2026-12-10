const fs=require('fs');
function replay(data){
 const check=(b,m)=>{if(!b)throw Error(m)}, mod=(a,p)=>((a%p)+p)%p;
 function gcd(a,b){while(b!==0n){let t=a%b;a=b;b=t}return a}
 const sq=([x,y])=>x*x+y*y;
 let cases=[],totalPairs=0,totalPrimeChecks=0,totalTypeChecks=0,totalFiberPairs=0;
 for(const r of data){
  const primes=r.blocks.flat();let q=primes.reduce((a,p)=>a*BigInt(p),1n);
  let roots=new Map();for(let p of primes){let a=1,b=0;for(;a*a<p;a++){let v=p-a*a;b=Math.trunc(Math.sqrt(v));if(b*b===v)break}check(a*a+b*b===p,"representation");let P=BigInt(p),inv=1n;while(BigInt(a)*inv%P!==1n)inv++;roots.set(p,mod(BigInt(b)*inv,P))}
  const zero=(z,p,opp=false)=>mod(z[1]+(opp?1n:-1n)*roots.get(p)*z[0],BigInt(p))===0n;
  for(const label of ["control","optimized"]){
   let s=r[label],A=s.points.map(a=>a.z.map(BigInt)),B=A.map(z=>[-z[0],-z[1]]),n=A.length;
   let set=new Set([...A,...B].map(z=>z.toString()));check(set.size===2*n&&n===s.n,"distinct");
   let T=A.map(z=>r.blocks.map(bl=>{let list=bl.filter(p=>!zero(z,p));check(list.length===1,"one omitted prime");totalTypeChecks+=bl.length;return bl.indexOf(list[0])}));
   check(T.every((t,i)=>t.join(",")===s.points[i].t.join(",")),"type mismatch");
   let projections=r.blocks.map((_,j)=>new Set(T.map(t=>t[j])).size);
   for(const a of A)for(const p of r.targets)check(!zero(a,p,true),"common opposite target factor");
   let quotas=[0,0,0,0];for(let t of T)quotas[t[t.length-1]%4]++;check(quotas.join(",")===r.quotas.join(","),"quotas");
   let X=A.reduce((m,z)=>sq(z)>m?sq(z):m,0n);check(X===BigInt(s.X),"radius");check(q===BigInt(s.q)&&X<q*q,"subperiod");
   let palette=new Set(),profiles=new Set(),g=0n,E=0,delta=r.blocks.length,opp=r.targets.map(()=>0),omit=r.targets.map(()=>0),erase=r.targets.map(()=>0),collisionPairs=0,singletonBound=0,maxLow=0;
   for(let i=0;i<n;i++){
    let fibers=new Map(),rowE=0,low=0;
    for(let j=0;j<n;j++){
     let v=[A[i][0]-B[j][0],A[i][1]-B[j][1]],L=sq(v),str=L.toString();check(L>0n,"zero distance");palette.add(str);g=gcd(g,L);totalPairs++;
     let t=T[i],u=T[j],hidden=new Set(),ds=0,pr=[];
     for(let k=0;k<t.length;k++){
      let bl=r.blocks[k];pr.push([Math.min(t[k],u[k]),Math.max(t[k],u[k])].join(":"));
      if(t[k]!==u[k]){ds++;if(L%BigInt(bl[u[k]])===0n)hidden.add(k)}
      for(let l=0;l<bl.length;l++){let p=bl[l],isOmit=t[k]===l||u[k]===l;check(zero(v,p)===!isOmit,"chosen prime fingerprint");if(!isOmit)check(L%BigInt(p)===0n,"coverage");totalPrimeChecks++}
     }
     if(i!==j)delta=Math.min(delta,ds);rowE+=hidden.size;if(hidden.size===0)low++;profiles.add(pr.join("|"));
     for(let k=0;k<r.targets.length;k++){let p=r.targets[k],P=BigInt(p),j0=r.blocks.findIndex(bl=>bl.includes(p)),l=r.blocks[j0].indexOf(p);
      // Compare signed residues directly using the independently computed modular root.
      let a=mod(A[i][1]+roots.get(p)*A[i][0],P),b=mod(A[j][1]+roots.get(p)*A[j][0],P),op=(a+b)%P===0n;
      let signOpp=(((t[t.length-1]^u[u.length-1])>>k)&1)!==0;check(op===signOpp,"sign class");
      if(op)opp[k]++;if(t[j0]===l||u[j0]===l){omit[k]++;if(L%P===0n)erase[k]++;check((L%P===0n)===op,"target erasure")}
     }
     let f=fibers.get(str)||[];for(let item of f){for(let k=0;k<u.length;k++)if(T[item.j][k]!==u[k])check(hidden.has(k)||item.hidden.has(k),"hidden-coordinate containment");collisionPairs++}f.push({j,hidden});fibers.set(str,f)
    }
    E+=rowE;maxLow=Math.max(maxLow,low);singletonBound=Math.max(singletonBound,fibers.size)
   }
   let th=Math.floor((delta-1)/2)+1,bound=Math.max(0,n-Math.floor(E/(n*th)));
   check(palette.size===s.K&&profiles.size===s.profiles&&g===1n&&g===BigInt(s.g),"palette or primitive");
   check(E===s.E&&delta===s.delta&&bound===s.bound&&maxLow===s.cleanPins&&collisionPairs===s.collisionPairs&&palette.size>=bound,"code");
   check(opp.join()===s.opposite.join()&&omit.join()===s.omitted.join()&&erase.join()===s.erased.join(),"counts");
   totalFiberPairs+=collisionPairs;
   cases.push({label,n,K:palette.size,profiles:profiles.size,projectionSizes:projections,fullProjection:projections.every((v,j)=>v===r.blocks[j].length),radiusSquared:X.toString(),q:q.toString(),gcd:g.toString(),E,delta,bound,largestPinnedPalette:singletonBound,cleanPinnedLower:maxLow,oppositePairs:opp,omitted:omit,erased:erase,collisionPairs})
  }
  check(r.control.X===r.optimized.X,"equal actual radius")
 }
 return{cases,totalPairs,totalPrimeChecks,totalTypeChecks,totalFiberPairs}
}
console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2]||'signed-residue-masks.json','utf8'))),null,2));
