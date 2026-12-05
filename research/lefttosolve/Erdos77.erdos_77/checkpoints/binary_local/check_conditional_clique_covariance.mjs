// Every partial assignment: 0/1 pins and independent fair free vertices.
import assert from 'node:assert/strict'

function testGraph(n,redDifferences,r,s) {
  const base=Array.from({length:n},(_,i)=>3**i)
  const all=2**n-1,states=3**n
  function pop(mask){let k=0;while(mask){k++;mask&=mask-1}return k}
  function family(k,col){
    const result=[]
    for(let mask=0;mask<=all;mask++)if(pop(mask)===k){
      let ok=true
      for(let i=0;i<n;i++)if(mask>>i&1)for(let j=i+1;j<n;j++)if(mask>>j&1&&redDifferences.includes(j-i)!==col)ok=false
      if(ok)result.push(mask)
    }
    return result
  }
  const F=family(r,true),H=family(s,false)
  const D=new Int32Array(states), X=new Int32Array(states), Y=new Int32Array(states), XY=new Int32Array(states)
  assert(2**n*F.length*H.length<2**31)
  assert(n*(2**n)**2*F.length*H.length<Number.MAX_SAFE_INTEGER)
  const signs=Array.from({length:n+1},()=>({negative:0,zero:0,positive:0}))
  let lo=Infinity,hi=-Infinity,loCode=null,hiCode=null,loSurplus=Infinity
  for(let a=0;a<states;a++){
    let z=a, mask=0, free=0, first=0
    for(let i=0;i<n;i++){
      const k=z%3;z=Math.floor(z/3)
      if(k===1)mask|=1<<i
      if(k===2){free++;if(first===0)first=base[i]}
    }
    if(first===0){
      const hits=E=>E.filter(e=>(mask&e)===0||(mask&e)===e).length
      D[a]=1;X[a]=hits(F);Y[a]=hits(H);XY[a]=X[a]*Y[a]
      assert(X[a]>=1&&Y[a]>=1)
    }else{
      const left=a-2*first,right=a-first
      D[a]=D[left]+D[right];X[a]=X[left]+X[right];Y[a]=Y[left]+Y[right];XY[a]=XY[left]+XY[right]
    }
    let dot=0
    z=a
    for(let i=0;i<n;i++){
      const k=z%3;z=Math.floor(z/3)
      if(k===2){const L=a-2*base[i],R=a-base[i];dot+=(X[R]-X[L])*(Y[R]-Y[L])}
    }
    const cov=D[a]*XY[a]-X[a]*Y[a]
    assert.equal(cov,dot)
    const surplus=(X[a]-D[a])*(Y[a]-D[a])+dot
    assert.equal(surplus,D[a]*(XY[a]-X[a]-Y[a]+D[a]))
    assert(surplus>=0)
    const v=cov/(D[a]*D[a])
    if(v<lo){lo=v;loCode=a}
    if(v>hi){hi=v;hiCode=a}
    loSurplus=Math.min(loSurplus,surplus/(D[a]*D[a]))
    signs[free][cov<0?'negative':cov>0?'positive':'zero']++
  }
  return {n,redDifferences,r,s,red_cliques:F.length,blue_cliques:H.length,partial_assignments:states,
    minimum_conditional_covariance:lo,maximum_conditional_covariance:hi,minimum_surplus:loSurplus,
    minimum_ternary_code:loCode,maximum_ternary_code:hiCode,covariance_signs_by_number_of_free_vertices:signs}
}
console.log(JSON.stringify([testGraph(5,[1,4],2,2),testGraph(13,[1,5,8,12],2,3)],null,2))
