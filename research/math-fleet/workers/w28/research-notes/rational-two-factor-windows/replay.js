'use strict'
function replay() {
  const abs=x=>x<0n?-x:x
  const test=(x,msg)=>{if(!x)throw Error(msg)}
  function gcd(a,b){while(b){let r=a%b;a=b;b=r}return abs(a)}
  const ps=[]
  for(let p=2n;p<=83n;p++)if(!ps.some(q=>p%q===0n))ps.push(p)
  const low=ps.filter(p=>p<=11n), rough=ps.filter(p=>p>11n)
  const cores=[[1n,1n]]
  for(const p of low)for(const [v,n] of cores.slice())cores.push([v*p,n*(p-1n)])
  const rows=[]
  for(const [a,b,right] of [[3n,4n,false],[5n,8n,false],[2n,3n,true]])
  for(const H of [128n,1024n,8192n]){
    const direct=new Set, inverted=new Set
    let triples=0,smallThird=0,largeThird=0,checks=0
    const tag=(v,p,q)=>[v,p,q].join('/')
    const hit=(j,m)=>(right?j>0n:j!==0n)&&abs(j)*H<=b*m
    for(const [v,n] of cores){
      const c=b*n,s=c-a*v
      if(s*H < -b*v)continue
      for(const p of rough)for(const q of rough)if(q>p){
        const m=v*p*q,j=c*(p-1n)*(q-1n)-a*m
        if(hit(j,m))direct.add(tag(v,p,q))
        const lhs=(s*p-c)*(s*q-c),rhs=c*c+s*(j-c)
        test(lhs===rhs,'prime factorization');checks++
        for(const r of rough)if(r>q){
          const t=m*r,k=c*(p-1n)*(q-1n)*(r-1n)-a*t
          if(hit(k,t)){triples++;if(p**3n<=H)smallThird++;else largeThird++}
        }
      }
      if(!s)continue
      const J=b*v*83n**2n/H
      for(let j=right?1n:-J;j<=J;j++)if(j){
        const N=c*c+s*(j-c)
        if(!N)continue
        for(const p of rough){
          const f=s*p-c
          if(!f||N%f)continue
          const g=N/f
          if((g+c)%s)continue
          const q=(g+c)/s
          if(q<=p||!rough.includes(q))continue
          if(hit(j,v*p*q))inverted.add(tag(v,p,q))
        }
      }
    }
    test(direct.size===inverted.size&&[...direct].every(k=>inverted.has(k)),'inverse list mismatch')
    rows.push({x:a+'/'+b,H:Number(H),right,pairHits:direct.size,threeHits:triples,smallThird,largeThird,identities:checks})
  }
  let charts=0,anchorHits=0,compositeHits=0
  const ds=[[13n,12n],[17n,16n],[19n,18n],[13n*17n,12n*16n],[19n*23n,18n*22n],[29n*31n,28n*30n]]
  for(const [v,n] of cores)for(const [d1,t1] of ds)for(const [d2,t2] of ds){
    if(gcd(d1,d2)>1n)continue
    const m=v*d1*d2,A=3n,b=4n,c=b*n,j=c*t1*t2-A*m
    for(const [a1,b1,a2,b2] of [[1n,1n,1n,1n],[15n,16n,21n,20n],[7n,8n,9n,10n]]){
      const s=c*a1*a2-A*v*b1*b2,k1=b1*t1-a1*d1,k2=b2*t2-a2*d2
      const f=s*d1+c*a2*k1,g=s*d2+c*a1*k2
      test(f*g===c*c*a1*a2*k1*k2+s*(b1*b2*j-c*k1*k2),'composite identity')
      charts++
      if(j>0n&&8n*j<=b*m&&k1<0n&&k2<0n){
        test(s!==0n&&f!==0n&&g!==0n,'automatic nonresonance')
        anchorHits++;if(d1>100n||d2>100n)compositeHits++
      }
    }
  }
  test(compositeHits>0&&rows.some(r=>r.pairHits>0),'vacuous fixture')
  return {format:1,primeLimit:83,smallPrimeCutoff:11,rows,compositeIdentities:charts,upperChartRightHits:anchorHits,upperChartRightHitsWithComposite:compositeHits}
}
if(require.main===module)console.log(JSON.stringify(replay(),null,2))
module.exports=replay
