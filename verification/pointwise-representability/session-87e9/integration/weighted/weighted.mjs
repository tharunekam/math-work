// Exact rational certificate for conditional weighted fiber counting.
// Sieve: 91c7b2. Source certificate: a639. Proof/test: sess-20261210-010820-87e9.
// From the repository root: node path/to/weighted.mjs > result.json
import {readFileSync} from "node:fs"
import {createHash} from "node:crypto"
import {strict as assert} from "node:assert"

const bytes = readFileSync("lemmas/SunPeelingCertificateA639.lean")
const blob = createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex")
assert.equal(blob, "31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f")
const src = bytes.toString("utf8")
const rowsOf = name => {
  const a = src.match(new RegExp("def "+name+" : List [A-Za-z]+ := \\[([^\\]]*)\\]"))[1]
  return Array.from(a.matchAll(/\(([^()]+)\)/g), m => m[1].split(",").map(BigInt))
}
const nat = name => BigInt(src.match(new RegExp("def "+name+" : Nat := (\\d+)"))[1])
const gcd = (a,b) => { while(b) [a,b]=[b,a%b]; return a }
const ceil = (x,y) => (x+y-1n)/y
const rows=rowsOf("rows"), core=rowsOf("coreRows"), steps=rowsOf("steps")
const period=nat("period"), reference=nat("survivorLowerBound")
assert.equal(rows.length,575); assert.equal(core.length,48); assert.equal(steps.length,231)
let active=rows, large=period, common=1n
const trace=[]
for(const [q,e,k] of steps){
  assert(q>k && q>1n && e>0n && large%q===0n)
  const M=large/q, power=q**e, yes=[], no=[]
  // The restored coordinate really is a complete digit modulo power.
  assert.equal(M%(power/q),0n)
  assert.equal(gcd(q,M/(power/q)),1n)
  assert.equal(large%power,0n)
  for (const [p,m] of active){
    assert(m>1n && large%m===0n)
    if(m%power===0n){
      const d=m/q
      assert(d>0n && m===q*d && M%d===0n && gcd(q,M/d)===1n)
      yes.push({p,m,d})
    } else {
      assert.equal(M%m,0n)
      no.push([p,m])
    }
  }
  assert.equal(BigInt(yes.length),k)
  trace.push({q,e,k,M,power,yes,a:q-k})
  active=no
  large=M
  common*=q-k
}
assert.deepEqual(active,core)
assert.equal(large,2027025n)
assert.equal(735n*common,reference)
trace.reverse()

// Underestimate each geometric factor ((d+1)/d)^((r-1)/r)
// by its exact lower 12-decimal rational; check both bounding integers.
const scale=10n**12n
function factor(d,r) {
  const left=d**(r-1n)
  const right=scale**r*(d+1n)**(r-1n)
  let lo=scale,hi=2n*scale
  while(hi-lo>1n){
    const mid=(lo+hi)/2n
    if(mid**r*left<=right) lo=mid
    else hi=mid
  }
  assert(lo**r*left<=right && (lo+1n)**r*left>right)
  return lo
}
let num=1n,den=1n,hmNum=1n,hmDen=1n,charged=0,forced=0
const gains=[]
for(const [i,stage] of trace.entries()){
  const {q,k,a,yes,M}=stage
  const terms=yes.map(({p,m,d})=>{
    ++charged
    const witnesses=[]
    for(let j=0;j<i;j++){
      const prev=trace[j]
      if(d%prev.power===0n){
        // All later increments vanish at the earlier digit modulus.
        assert.equal(M%prev.power,0n)
        witnesses.push(j)
      }
    }
    assert(witnesses.length<=1)
    if(witnesses.length===0) return {p,m,r:1n}
    ++forced
    const j=witnesses[0]
    return {p,m,r:trace[j].a,earlier:j}
  })
  terms.sort((x,y)=>x.r===y.r ? Number(x.p-y.p) : Number(y.r-x.r))
  for(const [index,row] of terms.entries()){
    const {r,p,m,earlier}=row
    if(r===1n) continue
    const b=a+BigInt(index), multiplier=factor(b,r)
    num*=multiplier; den*=scale
    hmNum*=r*(b+1n); hmDen*=r*b+1n
    const earlierStage=trace[earlier]
    gains.push({restore_index:i,radix:Number(q),charged:Number(k),rank:index+1,
      p:Number(p),m:Number(m),forced_index:earlier,power:Number(earlierStage.power),
      r:Number(r),b:Number(b),scaled_factor_floor:String(multiplier)})
  }
}
const h=gcd(hmNum,hmDen)
const perSeed=ceil(common*num,den)
const bound=735n*perSeed
assert(100000000n*num>332143338n*den)
assert(1000n*hmNum>3303n*hmDen)
assert(bound<=period)
assert(8202111171n*bound>=period)
// Group the guaranteed gains by the earlier digit that decides them.
const buckets = new Map()
for(const t of gains) {
  let h=t.forced_index
  if(!buckets.has(h)) buckets.set(h,[])
  buckets.get(h).push(t)
}
let U=1n,V=1n
const grouped=[]
for(const [h,ts] of buckets){
  const r=trace[h].a
  let top=1n,bot=1n,s=0n,z=1n
  for(const t of ts){
    assert.equal(r,BigInt(t.r))
    const b=BigInt(t.b)
    top*=b+1n; bot*=b
    s=s*(b+1n)+z; z*=b+1n
  }
  let u=top*(r*z-s),v=bot*r*z,method="linear"
  const D=10n**15n
  if (u<=0n || u**r*bot**(r-1n)<v**r*top**(r-1n)){
    method="geometric"
    let lo=D,hi=D*top/bot+1n
    const rhs=D**r*top**(r-1n),coef=bot**(r-1n)
    while(hi-lo>1n){
      let mid=(hi+lo)/2n
      if(mid**r*coef<=rhs)lo=mid
      else hi=mid
    }
    assert(lo**r*coef<=rhs && (lo+1n)**r*coef>rhs)
    if(lo*v>u*D){u=lo;v=D} else method="linear"
  }
  const g=gcd(u,v)
  u/=g;v/=g
  U*=u;V*=v
  grouped.push({forced_index:h,radix:Number(trace[h].q),r:Number(r),terms:ts.length,method,numerator:String(u),denominator:String(v)})
}
const cb=735n*ceil(common*U,V)
assert(U*10n**8n>332406861n*V)
assert(cb>bound && cb<=period && cb*8195608768n>=period)
console.log(JSON.stringify({
  grouped_lower:String(cb),grouped_reciprocal_ceiling:String(ceil(period,cb)),
  grouped_gain_times_10e15_floor:String(U*(10n**15n)/V),grouped,
  claim:"Conditional integer bound from at least 735 distinct admissible core seeds; not a Lean result.",
  certificate_blob:blob,core_period:2027025,stage_count:trace.length,charged,
  rows_with_forced_coordinate:forced,improved_rows:gains.length,
  improved_stages:new Set(gains.map(t=>t.restore_index)).size,
  factor_denominator:String(scale),harmonic_gain:[String(hmNum/h),String(hmDen/h)],
  gain_times_billion_floor:String(1000000000n*num/den),
  period:String(period),old_bound:String(reference),per_seed_lower:String(perSeed),
  new_bound:String(bound),reciprocal_density_ceiling:String(ceil(period,bound)),gains
},null,2))
