'use strict'
// The lists are the rank-31 and rank-34 rows independently obtained by two
// 17,179,869,184-tick programs on W383 commit 0daecb55ad2b0a6466b1f5a43a12951996ac5d6b.
const phase31 = [0,4,150994944,526385156,553648128,578813956,1063256068,1870659584,2080374788]
const phase34 = [0,4,1870659584,7505707012,10737418240,12608077824,12817793028,13035896832,13463715844,13948157956,15032385540]

function differences(set,period) {
  const table=new Map(),support=new Set(set),trips=[]
  for (const a of set) for (const b of set) {
    if (a===b) continue
    const d=(b-a+period)%period
    if (!table.has(d)) table.set(d,[])
    table.get(d).push([a,b])
    if (support.has((b+d)%period)) trips.push([a,b,(b+d)%period])
  }
  const mult={}
  for (const pairs of table.values()) mult[pairs.length]=(mult[pairs.length]||0)+1
  return {orderedNonzeroDifferences:table.size,multiplicities:mult,threeTermProgressions:trips}
}
function startup(limit) {
  let line=1n,origin=0n
  const center=[1]
  for (let t=1;t<=limit;t++) {
    line=(line<<2n)^((line<<1n)|line)
    origin++
    center.push(Number((line>>origin)&1n))
  }
  const same=[]
  for (let n=1;n<=limit;n++) {
    let row=1n
    const k=BigInt(n),mask=(1n<<k)-1n
    for (let t=0;t<n;t++) {
      const left=((row<<1n)|(row>>(k-1n)))&mask
      const right=(row>>1n)|((row&1n)<<(k-1n))
      row=left^(row|right)
    }
    if (Number(row&1n)===center[n]) same.push(n)
  }
  return same
}
function verify() {
  const a=differences(phase31,2**31),b=differences(phase34,2**34)
  const small=startup(82)
  if (String(small)!=='8' || a.orderedNonzeroDifferences!==72 || a.multiplicities[1]!==72 ||
      b.orderedNonzeroDifferences!==100 || b.threeTermProgressions.length!==0 ||
      b.multiplicities[1]!==92 || b.multiplicities[2]!==6 || b.multiplicities[3]!==2) throw Error('census')
  return {rank31:a,rank34:b,positiveAgreementThrough82:small}
}
if (typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(verify(),null,2))
