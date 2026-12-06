// Run with node verify-binary-normal.mjs. Coefficients are exact integers.
// A monomial A^i E^j is encoded as 128*i+j; all encountered exponents are smaller.
const stride = 128
const monomial = (i, j, coefficient = 1n) =>
  coefficient === 0n ? new Map() : new Map([[stride*i + j, coefficient]])
const constant = value => monomial(0, 0, BigInt(value))
const A = monomial(1, 0)
const E = monomial(0, 1)
const one = constant(1)
const zero = constant(0)

function add(left, right, factor = 1n) {
  const result = new Map(left)
  for (const [exponent, coefficient] of right) {
    const value = (result.get(exponent) ?? 0n) + factor*coefficient
    if (value === 0n) result.delete(exponent)
    else result.set(exponent, value)
  }
  return result
}

function product(left, right) {
  const result = new Map()
  for (const [leftExponent, leftCoefficient] of left) {
    for (const [rightExponent, rightCoefficient] of right) {
      if (leftExponent%stride + rightExponent%stride >= stride) throw Error('E degree overflow')
      const exponent = leftExponent + rightExponent
      const value = (result.get(exponent) ?? 0n) + leftCoefficient*rightCoefficient
      if (value === 0n) result.delete(exponent)
      else result.set(exponent, value)
    }
  }
  return result
}

const scale = (value, factor) => product(value, constant(factor))
const sum = terms => terms.reduce((s, term) => add(s, term), zero)
const maxTerm = value => Math.max(...value.keys())

function gcd(a, b) {
  if (a < 0n) a = -a
  if (b < 0n) b = -b
  while (b !== 0n) [a, b] = [b, a%b]
  return a
}

function primitive(value) {
  if (value.size === 0) return value
  let divisor = 0n
  for (const coefficient of value.values()) divisor = gcd(divisor, coefficient)
  if (value.get(maxTerm(value)) < 0n) divisor = -divisor
  return new Map([...value].map(([exponent,c]) => [exponent, c/divisor]))
}

function quotient(numerator, denominator) {
  const result = new Map()
  let current = numerator
  const leading = maxTerm(denominator)
  while (current.size) {
    const exponent = maxTerm(current)
    if (exponent%stride < leading%stride ||
        Math.floor(exponent/stride) < Math.floor(leading/stride) ||
        current.get(exponent)%denominator.get(leading) !== 0n) {
      throw Error('Inexact polynomial quotient')
    }
    const difference = exponent - leading
    const factor = current.get(exponent)/denominator.get(leading)
    result.set(difference, factor)
    current = add(current, product(new Map([[difference, factor]]), denominator), -1n)
  }
  return result
}

function gradedLeadingTerm(value) {
  const degree = e => Math.floor(e/stride) + e%stride
  return [...value.keys()].sort((i,j) => degree(j)-degree(i) || j-i)[0]
}

// Integer elimination, normalized after every step. Membership is over Q.
function insert(basis, polynomial, allowNewPivot) {
  let current = primitive(polynomial)
  while (current.size) {
    const pivot = gradedLeadingTerm(current)
    const row = basis.get(pivot)
    if (!row) {
      if (allowNewPivot) basis.set(pivot, current)
      return false
    }
    const a = current.get(pivot)
    const b = row.get(pivot)
    const divisor = gcd(a,b)
    current = primitive(add(scale(current,b/divisor),row,-a/divisor))
  }
  return true
}

function multiplyMatrices(left, right) {
  return left.map(row => right[0].map((_,j) =>
    sum(row.map((v,i) => product(v,right[i][j])))))
}
function commutator(left, right) {
  const first = multiplyMatrices(left,right)
  const second = multiplyMatrices(right,left)
  return first.map((row,i) => row.map((v,j) => add(v,second[i][j],-1n)))
}
function coefficientMatrix(a,e) {
  return [
    [constant(3),constant(-3),scale(e,-4),zero],
    [scale(a,3),constant(3),constant(-2),scale(e,-12)],
    [zero,scale(a,6),constant(7),constant(3)],
    [zero,zero,scale(a,5),constant(15)]
  ]
}
function triples(length) {
  const result = []
  for (let i=0; i<length; i++) {
    for (let j=i+1; j<length; j++) {
      for (let k=j+1; k<length; k++) result.push([i,j,k])
    }
  }
  return result
}
function determinant(matrix) {
  const [x,y,z] = matrix
  const minor = (i,j) => add(product(y[i],z[j]),product(y[j],z[i]),-1n)
  return sum([product(x[0],minor(1,2)),product(x[1],minor(2,0)),product(x[2],minor(0,1))])
}
function threeRowMinors(matrix) {
  const result = []
  for (const rows of triples(matrix.length)) {
    for (const cols of triples(matrix[0].length)) {
      result.push(determinant(rows.map(i => cols.map(j => matrix[i][j]))))
    }
  }
  return result
}

const F = add(product(A,E),constant(-1))
const J = add(scale(product(F,F),27),scale(add(add(A,E),constant(-2)),16))
const commonFactor = primitive(product(F,J))
const M = coefficientMatrix(A,E)
const Q = coefficientMatrix(E,A).map(row => row.slice().reverse()).reverse()
// Independently expand (1) on a+b*t in the null frame, using a.b=1, a.a=b.b=0.
const coefficients = [A,one,one,E]
let normalCoefficientRows = 0
for (let output=0; output<2; output++) {
  for (let order=0; order<4; order++) {
    const sums = [zero,zero,zero,zero]
    for (let i=0; i<2; i++) {
      for (let j=0; j<2; j++) {
        for (let k=0; k<2; k++) {
          if (i+j+k!==order) continue
          for (let m=0; m<2; m++) {
            const left = i+m+output
            const right = j+k+1-m
            sums[right] = add(sums[right],coefficients[left],3n)
            sums[left] = add(sums[left],coefficients[right],-6n)
          }
          const action = i===0 ? M : Q
          for (let v=0; v<4; v++) sums[v]=add(sums[v],action[v][j+k+output])
        }
      }
    }
    if (sums.some(p => p.size!==0)) throw Error('Null-frame expansion failed')
    normalCoefficientRows++
  }
}
const C = commutator(M,Q)
const square = multiplyMatrices(C,C)
const first = commutator(square,M)
const second = commutator(square,Q)
const minors = threeRowMinors(first.map((row,i) => [...row,...second[i]]))
const basis = new Map()
for (const minor of minors) insert(basis,quotient(primitive(minor),commonFactor),true)
const witnesses = [
  add(A,E,-1n),
  sum([scale(product(A,E),27),scale(A,-14),scale(E,8),constant(-1)])
]
for (const witness of witnesses) {
  if (!insert(basis,witness,false)) throw Error('Missing quotient row-span witness')
}

// On J=0 take u=(AE-1)/4, A+E=2-27u^2 and AE=1+4u. All following
// univariate coefficients are represented by polynomials in the first slot.
const u = A
const trace = add(constant(2),scale(product(u,u),-27))
const norm = add(one,scale(u,4))
const rootA = [zero,one]
const rootE = [trace,constant(-1)]
function multiplyPair([p,q],[r,s]) {
  return [
    add(product(p,r),product(norm,product(q,s)),-1n),
    sum([product(p,s),product(q,r),product(trace,product(q,s))])
  ]
}
function powerPair(value,n) {
  let result = [one,zero]
  for (let i=0; i<n; i++) result = multiplyPair(result,value)
  return result
}
function normOnCurve(polynomial) {
  let p = zero
  let q = zero
  for (const [exponent,coefficient] of polynomial) {
    const value = multiplyPair(powerPair(rootA,Math.floor(exponent/stride)),powerPair(rootE,exponent%stride))
    p = add(p,value[0],coefficient)
    q = add(q,value[1],coefficient)
  }
  return sum([product(p,p),product(trace,product(p,q)),product(norm,product(q,q))])
}
function polynomialGcd(a,b) {
  a = primitive(a)
  b = primitive(b)
  while (b.size) {
    let r = a
    while (r.size && maxTerm(r)>=maxTerm(b)) {
      const delta = maxTerm(r)-maxTerm(b)
      const x = r.get(maxTerm(r))
      const y = b.get(maxTerm(b))
      const d = gcd(x,y)
      r = primitive(add(scale(r,y/d),product(b,new Map([[delta,-x/d]]))))
    }
    a = b
    b = r
  }
  return primitive(a)
}
const dF = [E,constant(-1),constant(-1),A]
const dPart = [one,add(scale(E,3),constant(-4)),add(scale(A,3),constant(-4)),one]
const w = dF.map((v,i) => [add(scale(product(F,v),54),scale(dPart[i],16))])
const Mw = multiplyMatrices(M,w)
const Qw = multiplyMatrices(Q,w)
const tangentMinors = threeRowMinors(w.map((row,i) => [...row,...Mw[i],...Qw[i]]))
const norms = tangentMinors.map(normOnCurve)
const actual = norms.reduce(polynomialGcd)
let expected = one
for (let i=0; i<3; i++) expected = product(expected,u)
for (let i=0; i<6; i++) expected = product(expected,add(constant(2),scale(u,9)))
if (add(actual,primitive(expected),-1n).size) throw Error('Unexpected curve gcd')
console.log(JSON.stringify({
  normalCoefficientRows, quotientMinors:minors.length, quotientRowRank:basis.size,
  rowSpanWitnesses:witnesses.length, tangentMinors:tangentMinors.length,
  normDegrees:norms.map(p => maxTerm(p)/stride), primitiveGcd:'u^3(9u+2)^6'
}))
