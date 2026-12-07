import assert from 'node:assert/strict'

const F = x => (x >> 1n) ^ (x | x << 1n)
const mask = width => (1n << BigInt(width))-1n
function fromTrace(bits) {
  let older = 0n, now = 0n, row = 0n
  for (let t=0; t<bits.length; t++) now |= BigInt(bits[t]) << BigInt(t)
  for (let j=0; j<bits.length; j++) {
    row |= (now & 1n) << BigInt(j)
    const next = ((now >> 1n) ^ (now | older)) & mask(bits.length-j-1)
    older = now
    now = next
  }
  return row
}
let state = 1522441309
function random(n) {
  state ^= state << 13
  state ^= state >>> 17
  state ^= state << 5
  return (state >>> 0) % n
}

let generated = 0, physicalBits = 0, matchingFactors = 0, recoveredBits = 0
for (let q=1; q<=9; q++) {
  for (let a=0; a<=4; a++) {
    for (let test=0; test<30; test++) {
      const n = 40, word = Array.from({length:n+a}, () => random(2))
      const decoder = Array.from({length:1 << (a+1)}, () => Array.from({length:q}, () => random(2)))
      const bits = []
      for (let i=0; i<n; i++) {
        const look = word.slice(i,i+a+1).reduce((v,b,j) => v+(b<<j),0)
        bits.push(...decoder[look])
      }
      const initial = fromTrace(bits), rows = [initial]
      for (const bit of bits) {
        assert.equal(Number(rows.at(-1)&1n),bit)
        rows.push(F(rows.at(-1)))
        physicalBits++
      }
      for (let i=0; i<n; i++) {
        for (let j=i+1; j<n; j++) {
          let available=0
          while (j+available<word.length && word[i+available]===word[j+available]) available++
          const l=Math.min(n-j,available-a)
          if (l<=0) continue
          assert.deepEqual(bits.slice(q*i,q*(i+l)),bits.slice(q*j,q*(j+l)))
          assert.equal(rows[q*i]&mask(q*l),rows[q*j]&mask(q*l))
          matchingFactors++
          recoveredBits+=q*l
        }
      }
      generated++
    }
  }
}
let goodTriples = 0
for (let y=0n; y<65536n; y++) {
  const r = Number(y&7n)
  if (r!==1 && r!==4) continue
  const y1=F(y), y2=F(y1), b=r===1 ? 1 : 0
  assert.deepEqual([y,y1,y2].map(z=>Number(z&1n)),[b,b,1-b])
  goodTriples++
}
const profiles = []
for (const n of [1n,2n,3n,5n,7n,17n,85n,255n,65535n,0x2345670123456789n]) {
  let x=n, bits=''
  for(let t=0; t<4096; t++) {bits+=String(x&1n);x=F(x)}
  const counts=[]
  for(let d=1;d<=14;d++){
    const distinct=new Set()
    for(let i=0;i+d<=bits.length;i++) distinct.add(bits.slice(i,i+d))
    counts.push(distinct.size)
  }
  profiles.push({seed:n.toString(),factorCounts:counts})
}
console.log(JSON.stringify({generated,physicalBits,matchingFactors,recoveredBits,goodTriples,
  observed: {length:4096,factorLengths:[1,14],profiles},
  scope:'Finite physical coding and reconstruction tests only. Asymptotic claims use the imported diagonal and bounded-lag theorems.'},null,2))
