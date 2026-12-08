'use strict'
function replay(){
  const check=(x,msg)=>{if(!x)throw Error(msg)}
  let lists=0,transitions=0,repeated=0,maxOccupancy=0
  const E=9,scale=1<<E
  function visit(ns){
    if(ns.length<E){for(let k=0;k<=2;k++)visit([...ns,k]);return}
    const b=[];for(let i=0;i<E;i++)for(let j=0;j<ns[i];j++)b.push(i+1)
    if(!b.length)return
    let cost=0,excess=0,sumS=0
    for(let i=0;i<b.length;i++){
      let a=b[i],c=b[i+1]??E
      cost+=Math.min(a,c-a);excess+=Math.max(0,c-2*a)
      if(i+1<b.length&&c>a){
        let S=0;for(let e=c;e<=E;e++)S+=ns[e-1]*(scale>>(e-c))
        sumS+=S;transitions++
      }else if(i+1<b.length)repeated++
    }
    check(cost===E-b[0]-excess,'gap telescope')
    check(sumS<=2*b.length*scale,'aggregate occupancy')
    maxOccupancy=Math.max(maxOccupancy,sumS);lists++
  }
  visit([])
  const ps=[2,3,5,7,11,13,17,19,23,29,31].map(BigInt)
  let actualHits=0,steps=0
  for(let mask=1;mask<(1<<ps.length);mask++){
    let p=ps.filter((_,i)=>mask>>i&1),n=p.reduce((a,b)=>a*b,1n),f=p.reduce((a,b)=>a*(b-1n),1n)
    let dj=4n*f-3n*n;if((dj<0n?-dj:dj)*256n>4n*n)continue
    actualHits++
    let u=1n,t=1n
    for(let i=0;i<p.length;i++){
      u*=p[i];t*=p[i]-1n
      // R_u-R_n <= sum of the unchosen reciprocal primes, checked over the exact common denominator n.
      let bound=p.slice(i+1).reduce((a,q)=>a+n/q,0n)
      check(t*(n/u)-f<=bound,'successor interval');steps++
    }
  }
  check(actualHits>0&&steps>0,'vacuous fixture')
  return {dyadicLists:lists,strictTransitions:transitions,repeatedTransitions:repeated,maxScaledOccupancy:maxOccupancy,actualHits,actualPrefixSteps:steps}
}
if(require.main===module)console.log(JSON.stringify(replay(),null,2))
module.exports=replay
