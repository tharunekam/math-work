import assert from 'node:assert/strict'

const dot = (x,y) => x.reduce((total,a,i) => total+a*y[i],0)
const plus = (...vectors) => vectors[0].map((_,i) => vectors.reduce((total,x) => total+x[i],0))
const scale = (t,x) => x.map(a => t*a)
const minus = (x,y) => plus(x,scale(-1,y))
const same = (x,y) => assert.ok(x.every((value,i) => Number.isSafeInteger(value) && value===y[i]))
const permutations = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]

function check(a,b) {
  const omega=a+b
  const equal=a===b
  const dims=equal?7:11
  const lower=[1,3], other=equal?lower:[5,7], top=equal?5:9
  const units=Array.from({length:dims},(_,i)=>Array.from({length:dims},(_,j)=>Number(i===j)))
  const zero=()=>Array(dims).fill(0)
  const rot=(x,weights)=>{
    const r=zero()
    for(const [j,weight] of weights){r[j]=-weight*x[j+1];r[j+1]=weight*x[j]}
    return r
  }
  const all=[...lower.map(j=>[j,a]),...(equal?[]:other.map(j=>[j,b])),[top,omega]]
  const M=x=>rot(x,all)
  const Ja=x=>rot(x,lower.map(j=>[j,1]))
  const Jb=x=>rot(x,other.map(j=>[j,1]))
  function tensor(partner) {
    const arr=Array(dims**3).fill(0)
    function term(v,i,j,k){
      const t=[i,j,k]
      for(const p of permutations)arr[(t[p[0]]*dims+t[p[1]])*dims+t[p[2]]]+=v
    }
    function triad(real,imag,i,j,k){
      term(real,i,j,k);term(-real,i+1,j+1,k);term(real,i,j+1,k+1);term(real,i+1,j,k+1)
      term(imag,i,j+1,k);term(imag,i+1,j,k);term(-imag,i,j,k+1);term(imag,i+1,j+1,k+1)
    }
    for(let u=0;u<lower.length;u++)for(let v=0;v<other.length;v++){
      const re=partner?2*u+v-2:1-u+2*v
      const im=partner?1+u-v:2*u+v-1
      triad(re,im,lower[u],other[v],top)
    }
    for(const [j] of all){
      if(!partner&&j===top)continue
      const weight=partner?j%4-2:j%3+1
      term(weight,0,j,j);term(weight,0,j+1,j+1)
    }
    term(partner?-2:3,0,0,0)
    return (x,y)=>{
      const result=zero()
      for(let k=0;k<dims;k++)for(let i=0;i<dims;i++)for(let j=0;j<dims;j++){
        result[k]+=arr[(k*dims+i)*dims+j]*x[i]*y[j]
      }
      return result
    }
  }
  const C=tensor(false),D=tensor(true)
  for(const u of units)for(const v of units)for(const product of [C,D]){
    same(M(product(u,v)),plus(product(M(u),v),product(u,M(v))))
  }
  const active=x=>{
    const f=C(x,x),g=D(x,x),mx=M(x)
    return plus(C(x,g),scale(-2,D(x,f)),scale(2,C(x,C(x,mx))),scale(5,C(x,M(f))),scale(-2,C(mx,f)))
  }
  const scalar=x=>dot(active(x),M(x))
  let cases=0
  for(const y of [units[top],units[top+1],plus(units[top],scale(-2,units[top+1]))]){
    same(C(y,y),zero())
    const K=x=>C(y,x),P=x=>D(y,x)
    const linear=x=>plus(C(D(y,y),x),scale(2,K(P(x))),scale(-4,P(K(x))),
      scale(16,K(M(K(x)))),scale(-4,M(K(K(x)))))
    const derivative=x=>minus(scale(0.5,minus(active(plus(y,x)),active(minus(y,x)))),active(x))
    for(const x of units)same(derivative(x),linear(x))
    const activeBasis=lower.flatMap(j=>[units[j],units[j+1]])
    const inputs=[...activeBasis,plus(activeBasis[0],scale(2,activeBasis[3])),
      plus(scale(-1,activeBasis[1]),activeBasis[2],activeBasis[3])]
    for(const x of inputs){
      const k=K(x),p=P(x),norm=dot(k,k),cross=dot(p,Jb(k))
      same(K(Ja(x)),scale(-1,Jb(k)));same(P(Ja(x)),scale(-1,Jb(p)))
      const skew=dot(linear(x),Ja(x))-dot(linear(Ja(x)),x)
      assert.equal(skew,-12*cross-2*(16*b+4*a)*norm)
      const second=(scalar(plus(x,y))+scalar(minus(x,y)))/2-scalar(x)-scalar(y)
      assert.equal(second,6*b*cross+4*(3*b*b-2*a*omega)*norm)
      assert.equal(second+b*skew/2,-4*omega*(b+2*a)*norm)
      cases++
    }
  }
  return cases
}
const cases=[[1,1],[1,2],[2,3],[3,2]].reduce((n,[a,b])=>n+check(a,b),0)
console.log(cases+' independent pointwise frequency checks passed.')
