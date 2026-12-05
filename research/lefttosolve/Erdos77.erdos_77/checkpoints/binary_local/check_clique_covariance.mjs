// Exact enumeration for two finite circulant graphs.
import assert from 'node:assert/strict'
import {createHash} from 'node:crypto'

function gcd(a,b){return b===0n ? a : gcd(b,a%b)}
function rational(a,b){const g=gcd(a,b);return String(a/g)+(b/g===1n ? '' : '/'+String(b/g))}
function graphCase(n,steps,r,s){
  const all=(1<<n)-1, red=[], blue=[]
  const pairs=[]
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j,steps.includes((j-i)%n)])
  function cliques(k,color){
    const out=[]
    for(let w=0;w<=all;w++){
      let b=w, pop=0
      while(b){pop++;b&=b-1}
      if(pop!==k)continue
      if(pairs.every(([i,j,v])=> !(w>>i&1) || !(w>>j&1) || v===color))out.push(w)
    }
    return out
  }
  red.push(...cliques(r,true));blue.push(...cliques(s,false))
  const forbiddenRed=cliques(2*r-1,true),forbiddenBlue=cliques(2*s-1,false)
  assert.equal(forbiddenRed.length,0);assert.equal(forbiddenBlue.length,0)
  const meets=red.reduce((n,e)=>n+blue.filter(f=>{const z=e&f;assert((z&(z-1))===0);return z!==0}).length,0)
  const min=[Infinity,Infinity], freq=new Map()
  for(let w=0;w<=all;w++){
    const count=F=>F.filter(e=>(w&e)===0 || (w&e)===e).length
    const x=count(red), y=count(blue)
    assert(x>0&&y>0)
    min[0]=Math.min(min[0],x); min[1]=Math.min(min[1],y)
    let b=w,z=0;while(b){z++;b&=b-1}
    const key=[z,x,y].join(',');freq.set(key,(freq.get(key)??0)+1)
  }
  const moments=[]
  for(const [p,q] of [[1n,1n],[1n,2n],[2n,3n]]){
    const D=(p+q)**BigInt(n);let x=0n,y=0n,xy=0n,tot=0n
    for(const [key,num]of freq){
      const [a,i,j]=key.split(',').map(Number)
      const w=BigInt(num)*p**BigInt(a)*q**BigInt(n-a)
      tot+=w;x+=w*BigInt(i);y+=w*BigInt(j);xy+=w*BigInt(i*j)
    }
    assert.equal(tot,D)
    const cov=xy*D-x*y
    const rhs=BigInt(meets)*p*q*(p**BigInt(r-1)-q**BigInt(r-1))*(p**BigInt(s-1)-q**BigInt(s-1))
    assert.equal(cov*(p+q)**BigInt(r+s),rhs*D*D)
    if(p===q){
      assert.equal(cov,0n)
      assert((x-D)*(y-D)>=2n*D*BigInt((red.length-1)*(blue.length-1)))
    }
    moments.push({p:rational(p,p+q),mean_red:rational(x,D),mean_blue:rational(y,D),mean_product:rational(xy,D),covariance:rational(cov,D*D)})
  }
  return {n,red_cyclic_differences:steps,r,s,red_cliques:red.length,blue_cliques:blue.length,intersecting_opposite_pairs:meets,red_blue_minima:min,number_of_vertex_colorings:all+1,larger_red_forbidden:forbiddenRed.length,larger_blue_forbidden:forbiddenBlue.length,moments,edge_colors_sha256:createHash('sha256').update(pairs.map(([i,j,v])=>[i,j,Number(v)].join(',')).join('\n')+'\n').digest('hex')}
}
console.log(JSON.stringify([graphCase(5,[1,4],2,2),graphCase(13,[1,5,8,12],2,3)],null,2))
