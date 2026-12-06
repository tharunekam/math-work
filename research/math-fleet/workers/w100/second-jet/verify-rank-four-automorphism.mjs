import assert from 'node:assert/strict'

// Exponents are short strings so monomials remain visibly independent.
const symbols = ['z','x','u','y','v','b','c','A','B','S','p','q']
const zero = () => new Map()
const unit = '0'.repeat(symbols.length)
const constant = n => n === 0 ? zero() : new Map([[unit, BigInt(n)]])
const variable = name => {
  const i = symbols.indexOf(name)
  assert.ok(i >= 0)
  return new Map([[unit.slice(0,i)+'1'+unit.slice(i+1), 1n]])
}
function accumulate(result, key, value) {
  const sum = (result.get(key) ?? 0n) + value
  if (sum) result.set(key, sum)
  else result.delete(key)
}
function add(...terms) {
  const result = zero()
  for (const term of terms) for (const [key,value] of term) accumulate(result,key,value)
  return result
}
function mul(...terms) {
  return terms.reduce((left,right) => {
    const result = zero()
    for (const [p,a] of left) for (const [q,b] of right) {
      const key = [...p].map((n,i) => {
        const sum = Number(n)+Number(q[i])
        assert.ok(sum < 10)
        return String(sum)
      }).join('')
      accumulate(result,key,a*b)
    }
    return result
  },constant(1))
}
const k = (n,...terms) => mul(constant(n),...terms)
const sq = u => mul(u,u)
function derivative(poly,symbol) {
  const i = symbols.indexOf(symbol)
  return new Map([...poly].filter(([m]) => m[i] !== '0').map(([m,a]) => [
    m.slice(0,i)+String(Number(m[i])-1)+m.slice(i+1), a*BigInt(m[i])
  ]))
}
function specialize(poly,values) {
  const idx = Object.entries(values).map(([key,n]) => [symbols.indexOf(key),BigInt(n)])
  const result = zero()
  for (const [key,coefficient] of poly) {
    let term = coefficient
    const exponents = [...key]
    for (const [i,value] of idx) {
      term *= value ** BigInt(exponents[i])
      exponents[i] = '0'
    }
    accumulate(result,exponents.join(''),term)
  }
  return result
}
const dot = (a,b) => add(...a.map((x,i) => mul(x,b[i])))
const [z,x,u,y,v,b,c,A,B,S,p,q] = symbols.map(variable)
const X = add(sq(x),sq(u)), Y = add(sq(y),sq(v))
const re = add(mul(x,x,y),k(-1,u,u,y),k(2,x,u,v))
const im = add(k(2,x,u,y),k(-1,x,x,v),mul(u,u,v))
const potential = add(k(2,b,z,z,z),mul(b,z,X),mul(c,re))
// Scale the second potential by 3 to retain integral coefficients.
const partner = add(mul(A,z,z,z),k(3,B,z,X),k(3,S,z,Y),k(3,p,re),k(-3,q,im))
const coords = symbols.slice(0,5)
const grad = poly => coords.map(sym => derivative(poly,sym))
const F = grad(potential), G = grad(partner)
const orthogonal = dot(F,G)
assert.deepEqual(specialize(orthogonal,{x:0,u:0}), k(18,b,z,z,add(mul(A,z,z),mul(S,Y))))
assert.deepEqual(specialize(orthogonal,{y:0,v:0,A:0,S:0}),
  add(k(30,b,B,z,z,X), k(3,add(mul(b,B),mul(c,p)),X,X)))
assert.deepEqual(specialize(orthogonal,{A:0,B:0,S:0,p:0}), k(-12,b,z,q,im))
// At (0,t,1), use x as the indeterminate t.
const Fpoint = F.map(poly => specialize(poly,{z:0,u:0,y:1,v:0}))
assert.deepEqual(Fpoint,[mul(b,x,x),k(2,c,x),zero(),mul(c,x,x),zero()])
// F(Mv) has coordinates (0,it,2i). Rename the remaining u exponent to x.
function renameUtoX(poly) {
  const result=zero()
  for (const [key,a] of poly) {
    assert.equal(key[1],'0')
    accumulate(result,key[0]+key[2]+'0'+key.slice(3),a)
  }
  return result
}
const FMpoint = F.map(poly => renameUtoX(specialize(poly,{z:0,x:0,y:0,v:2})))
assert.deepEqual(FMpoint,[mul(b,x,x),k(4,c,x),zero(),k(-1,c,x,x),zero()])
const MF = [zero(),k(-1,Fpoint[2]),Fpoint[1],k(-2,Fpoint[4]),k(2,Fpoint[3])]
assert.deepEqual(add(k(3,dot(MF,MF)),k(-2,dot(Fpoint,FMpoint))),
  add(k(-4,c,c,x,x),k(14,c,c,x,x,x,x),k(-2,b,b,x,x,x,x)))
console.log('Six exact polynomial identities passed for the rank-four circle-action reduction.')
