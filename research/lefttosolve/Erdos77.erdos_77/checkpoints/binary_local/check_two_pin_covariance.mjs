// Integer checks of the two-pinned colorings and summed clique-incidence bounds.
import assert from 'node:assert/strict'

function verify(n,diffs,r,s) {
  const full=(1<<n)-1
  const bit=(a,i)=>(a>>i)&1
  const pop=a=>{let t=0;while(a){t++;a&=a-1}return t}
  const gl=(i,j)=>diffs.includes((n+j-i)%n)
  const make=(k,c)=>Array.from({length:full+1},(_,v)=>v).filter(v=>{
    if(pop(v)!==k)return false
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if(bit(v,i)&&bit(v,j)&&gl(i,j)!==c)return false
    return true
  })
  const F=make(r,true),H=make(s,false)
  const code=(L,i,j)=>i===j?0:L.filter(e=>bit(e,i)&&bit(e,j)).length
  const f=F.length,h=H.length,A=f-2**(r-1),B=h-2**(s-1)
  const counts=Array.from({length:full+1},(_,x)=>[x,F.filter(e=>(x&e)===0||(x&e)===e).length,H.filter(e=>(x&e)===0||(x&e)===e).length])
  assert(counts.every(([,x,y])=>x>=1&&y>=1))
  const DF=Array.from({length:n},(_,v)=>F.filter(e=>bit(e,v)).length)
  const DH=Array.from({length:n},(_,v)=>H.filter(e=>bit(e,v)).length)
  const J=DF.reduce((a,d,v)=>a+d*DH[v],0)
  const face=2**(n-2), outcomes=new Map(),minimum=[Infinity],maximum=[-Infinity]
  let Mtotal=0,aggregate=0
  for(let u=0;u<n;u++)for(let w=u+1;w<n;w++){
    const dF=code(F,u,w), dH=code(H,u,w)
    assert.equal(dF*dH,0)
    let M=0
    for(let v=0;v<n;v++)M+=code(F,v,u)*code(H,v,w)+code(F,v,w)*code(H,v,u)
    Mtotal+=M
    let margin=(A-dF)*(B-dH)-M
    assert(margin>=0)
    aggregate+=margin
    if(margin<minimum[0])minimum.splice(0,minimum.length,margin,u,w)
    if(margin>maximum[0])maximum.splice(0,maximum.length,margin,u,w)
    const k=[dF,dH,M,margin].join(',')
    outcomes.set(k,(outcomes.get(k)??0)+1)
    for(const same of [false,true]){
      let x=0,y=0,xy=0,num=0
      for(const [mask,i,j] of counts)if(bit(mask,u)===1&&bit(mask,w)===Number(same)){x+=i;y+=j;xy+=i*j;num++}
      assert.equal(num,face)
      const q=same?1:-1
      assert.equal(x*2**(r-1),face*(f+q*dF))
      assert.equal(y*2**(s-1),face*(h+q*dH))
      assert.equal((xy*face-x*y)*2**(r+s-2),q*M*face*face)
    }
  }
  const choose2=a=>a*(a-1)/2
  assert.equal(Mtotal,(r-1)*(s-1)*J)
  const lhs=(r-1)*(s-1)*J+B*choose2(r)*f+A*choose2(s)*h
  const rhs=choose2(n)*A*B
  assert.equal(aggregate,rhs-lhs)
  return {n,diffs,r,s,f,h,J,A,B,verified_pinned_distributions:2*choose2(n),assignments_per_pinned_distribution:face,local_cases:[...outcomes].map(([k,count])=>({dF_dH_M_margin:k.split(',').map(Number),count})),minimum_margin_at:minimum,maximum_margin_at:maximum,summed_bound:{left:lhs,right:rhs,slack:aggregate}}
}
console.log(JSON.stringify([verify(5,[1,4],2,2),verify(13,[1,5,8,12],2,3)],null,2))
