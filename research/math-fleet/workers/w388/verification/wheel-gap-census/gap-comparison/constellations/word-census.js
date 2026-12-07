'use strict'
const primes = [3, 5, 7, 11, 13, 17]
function gcd(a, b) {
  while (b) [a, b] = [b, a % b]
  return a
}
function wheelWords(units, order) {
  const ans = new Set()
  const r = order - 1
  for (let i = 0; i + r < units.length; i++) {
    const word = []
    for (let j = 1; j <= r; j++) word.push(units[i+j] - units[i+j-1])
    ans.add(word.join(','))
  }
  return ans
}
function equalSets(a,b) {
  return a.size === b.size && [...a].every(x => b.has(x))
}
function wheelCensus() {
  let P = 2, units = [1]
  const rows = []
  for (const p of primes) {
    const inherited = []
    for (let t = 0; t < p; t++) {
      for (const u of units) {
        const z = u+t*P
        if (z % p) inherited.push(z)
      }
    }
    P *= p
    units = Array.from({length:P},(_,i)=>i).filter(i=>gcd(i,P)===1)
    if (units.length !== inherited.length) throw Error('unit count mismatch')
    const counts = []
    for (let k=2; k<=6; k++) {
      const a=wheelWords(units,k), b=wheelWords(inherited,k)
      if (!equalSets(a,b)) throw Error('different finite words')
      counts.push(a.size)
    }
    rows.push({p, modulus:P, units:units.length, finiteWordsK2Through6:counts})
  }
  return rows
}
function rotations(a, n) {
  const lookup = new Set(a)
  return Array.from({length:n},(_,u)=>a.filter(v=>lookup.has((v+u)%n)).length)
}
function collisionCensus() {
  let tests = 0, totalRepresentations = 0, totalCollisions = 0
  for (const n of [5,6,7,8,11,13]) for(let serial=0;serial<9;serial++) {
    for(let k=2; k<=5;k++) {
      const sets=Array.from({length:k},(_,i)=>
        Array.from({length:n},(_,v)=>v).filter(v=>
          (v*v+(i+1)*v+(serial+i+1)*(serial+2))%(n+2) <= Math.floor(n/3)+i%2))
      const r=sets.map(a=>rotations(a,n))
      const collisionFromShifts=Array.from({length:n},(_,u)=>
        r.reduce((acc,values)=>acc*values[u],1)).reduce((a,b)=>a+b,0)
      const freq=new Map()
      function visit(i,anchor,diff) {
        if(i===k) {
          const key=diff.join(',')
          freq.set(key,(freq.get(key)||0)+1)
          return
        }
        for(const z of sets[i]) visit(i+1,i===0?z:anchor,
          i===0?[]:diff.concat((z-anchor+n)%n))
      }
      visit(0,0,[])
      const collisionFromVectors=[...freq.values()].reduce((a,b)=>a+b*b,0)
      const representations=sets.reduce((a,b)=>a*b.length,1)
      if(collisionFromShifts!==collisionFromVectors ||
          representations**2>freq.size*collisionFromShifts) throw Error('collision mismatch')
      tests++
      totalRepresentations+=representations
      totalCollisions+=collisionFromShifts
    }
  }
  return {tests,totalRepresentations,totalCollisions}
}
function cappedUnionCensus() {
  let profiles=0, positiveBounds=0, tightBounds=0
  for(const p of [5,7,11,17,23,31,43,67]) for(let k=2;k<=6;k++) {
    for(let seq=0;seq<16;seq++) {
      const A=Array.from({length:k},(_,i)=>new Set(
        Array.from({length:p-1},(_,j)=>j+1).filter(z=>
          !Array.from({length:(seq+i)%4},(_,m)=>
            1+(5*seq+3*i+(i+1)*m)%(p-1)).includes(z))))
      if(A.some(a=>a.size===0)) continue
      for(let j=0;j<k;j++) {
        const others=A.filter((a,i)=>i!==j)
        const product=others.reduce((v,a)=>v*a.size,1)
        const eventCount=d=>product-others.reduce((v,a)=>v*(a.size-Number(a.has(d))),1)
        let total=0, totalByShift=0
        for(const x of A[j]) for(const y of A[j]) total+=eventCount((x-y+p)%p)
        for(let d=0;d<p;d++) {
          const pairs=[...A[j]].filter(x=>A[j].has((x-d+p)%p)).length
          totalByShift+=pairs*eventCount(d)
        }
        if(!Number.isSafeInteger(total)||total!==totalByShift) throw Error('cap count mismatch')
        const lost=A.reduce((v,a)=>v+p-a.size,p-A[j].size)
        const lower=(BigInt(k-1)*BigInt(p-lost)-BigInt((k-1)*(k-2)/2))*BigInt(p)**BigInt(k-1)
        if(BigInt(total)<lower) throw Error('capped Bonferroni lower bound failed')
        profiles++
        if(lower>0n) positiveBounds++
        if(lower===BigInt(total)) tightBounds++
      }
    }
  }
  return {profiles,positiveBounds,tightBounds}
}
const result={wheel:wheelCensus(),collision:collisionCensus(),cappedUnion:cappedUnionCensus()}
if (typeof module !== 'undefined' && require.main===module) console.log(JSON.stringify(result,null,2))
