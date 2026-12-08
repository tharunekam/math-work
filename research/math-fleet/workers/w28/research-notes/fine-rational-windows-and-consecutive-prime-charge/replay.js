'use strict'
function replay(){
  const ok=(g,s)=>{if(!g)throw Error(s)}
  const ab=x=>x<0n?-x:x
  const N=2048n,R=1000000n
  let sum=0n
  for(let i=1n;i<=N;i++){
    const a=2n*i>=N?2n:N,b=2n*i>=N?1n:N-i
    const den=N**21n*b**30n,goal=R**50n*i**21n*a**30n
    let lo=0n,hi=2n*R
    while(hi-lo>1n){let m=(lo+hi)/2n;if(m**50n*den>=goal)hi=m;else lo=m}
    sum+=hi
  }
  ok(sum===2045053650n&&sum<N*R,'integral')
  const ps=[]
  for(let n=2n;n<=83n;n++)if(!ps.some(p=>n%p===0n))ps.push(n)
  const cores=[[1n,1n]]
  for(const p of ps.filter(p=>p<=11n))for(const [v,f] of cores.slice())cores.push([v*p,f*(p-1n)])
  const rough=ps.filter(p=>p>11n)
  let identities=0,nonzero=0,twoWay=0,nearOne=0,polys=0,plotkinGrid=0
  const examples=[]
  for(const [v,f] of cores)for(const [a,b] of [[3n,4n],[5n,8n],[2n,3n]]){
    const c=b*f,s=c-a*v
    if(!s)continue
    for(const p of rough)for(const q of rough)if(p<q){
      const j=c*(p-1n)*(q-1n)-a*v*p*q,F=s*p-c,G=s*q-c
      ok(j===F*q-c*(p-1n)&&j===G*p-c*(q-1n),'inverse')
      ok(F*G===c*(c-s)+s*j,'hyperbola');identities++
      if(!F||!G||!j)continue
      nonzero++
      if(2n*ab(j)<ab(F)&&2n*ab(j)<ab(G))twoWay++
      if(2n*ab(s*j)<ab(F)&&2n*ab(s*j)<ab(G)){
        nearOne++
        if(examples.length<4)examples.push([String(a)+'/'+b,String(v),String(p),String(q),String(j)])
      }
      const diff=q-p
      ok(j===s*p*p+(s*diff-2n*c)*p+c*(1n-diff),'line curve');polys++
    }
  }
  for(let i=0n;i<=1000n;i++){
    // Nonnegative numerators of 2(1-a)^2/(2-3a)-8/9
    // and 2(1-2a)^2/(2-5a)-2/3 on their applicable intervals.
    const D=1000n
    if(2n*i<=D)ok(18n*(D-i)**2n-8n*D*(2n*D-3n*i)===2n*(3n*i-D)**2n,'8/9')
    if(4n*i<=D)ok(6n*(D-2n*i)**2n-2n*D*(2n*D-5n*i)>=0n,'2/3')
    plotkinGrid++
  }
  for(const [v,f,p,q,j0] of [[85n,64n,353n,929n,1n],[85n,64n,397n,719n,3n],[95n,72n,103n,1399n,3n],[2261n,1728n,101n,113n,21n]]){
    const prime=n=>{for(let i=2n;i*i<=n;i++)if(n%i===0n)return false;return n>1n}
    let c=4n*f,s=c-3n*v,F=s*p-c,G=s*q-c,j=c*(p-1n)*(q-1n)-3n*v*p*q
    ok(prime(p)&&prime(q)&&j===j0&&2n*ab(s*j)<ab(F)&&2n*ab(s*j)<ab(G),'actual scaled match')
    examples.push(['3/4',String(v),String(p),String(q),String(j)])
  }
  let factorSplits=0
  // M(i/32) M(j/32) <= 3 M(ij/1024), exact rational arithmetic.
  const M=(a,b)=>2n*a>=b?[2n,1n]:[b,b-a]
  for(let i=0n;i<=32n;i++)for(let j=0n;j<=32n;j++){
    let [a,b]=M(i,32n),[c,d]=M(j,32n),[e,f]=M(i*j,1024n)
    ok(a*c*f<=3n*b*d*e,'charge split');factorSplits++
  }
  let chargeGrowthTriples=0
  for(let A=1;A<=70;A++)for(let x=1;x<=A;x++)for(let y=x+1;y<=A+x;y++){
    ok(A+x<=2*A&&(A+x)*(y-x)<=A*y,'consecutive growth');chargeGrowthTriples++
  }
  const bp=[5n,7n,11n,13n,17n],deletions=[]
  for(let j=0;j<bp.length;j++){
    let direct=0n,deleted=0n
    for(let m=0;m<1<<bp.length;m++){
      function get(mask,omit){let top=1n,bot=1n,W=1n;for(let i=0;i<bp.length;i++){
        if(mask>>i&1){top*=bp[i]-1n;bot*=bp[i]}else if(i!==omit)W*=bp[i]-1n
      }return [20n*top>=15n*bot&&20n*top<=19n*bot,W]}
      if(m>>j&1){let [e,w]=get(m,-1);if(e)direct+=w}
      else{let [e,w]=get(m|1<<j,j);if(e)deleted+=w}
    }
    ok(direct===deleted&&direct>0n,'ordinary deletion');deletions.push(String(direct))
  }
  return {chargeGrowthTriples,deletions,quadrature:{cells:2048,roundingDenominator:1000000,upperNumerator:String(sum),upperDenominator:String(N*R)},identities,nonzero,twoWay,nearOne,polys,plotkinGrid,factorSplits,examples}
}
if(require.main===module)console.log(JSON.stringify(replay(),null,2))
module.exports=replay
