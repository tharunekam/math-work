// Tightness of the one-parent extension factor, on the zero history.
// Original finite sieve 91c7b2, certificate a639, conditional test 87e9.
import {readFileSync} from "node:fs"
import {createHash} from "node:crypto"
import {strict as assert} from "node:assert"
const bytes=readFileSync("lemmas/SunPeelingCertificateA639.lean")
const blob=createHash("sha1").update("blob "+bytes.length+"\0").update(bytes).digest("hex")
assert.equal(blob,"31e34dbb582fbcb5bdc3c6e7d263b9905ffbdc1f")
const src=bytes.toString()
function table(name) {
  const body=src.match(new RegExp("def "+name+" : List [A-Za-z]+ := \\[([^\\]]*)\\]"))[1]
  return Array.from(body.matchAll(/\(([^()]+)\)/g),m=>m[1].split(",").map(Number))
}
const rows=table("rows"),steps=table("steps"),core=table("coreRows")
let N=BigInt(src.match(/def period : Nat := (\d+)/)[1])
assert.equal(new Set(rows.map(r=>r[0])).size,rows.length)
const f=new Map(),trace=[]
let active=rows
for(const [q,e,k] of steps){
  const yes=[],no=[]
  for(const [p,m] of active)(m%q**e===0?yes:no).push([p,m])
  assert.equal(yes.length,k)
  assert(q>k && N%BigInt(q)===0n)
  N/=BigInt(q)
  for(const [j,[p,m]] of yes.entries()){
    assert(!f.has(p))
    const target=Number(BigInt(j+1)*N%BigInt(m))
    assert(target>0 && target<m)
    f.set(p,target)
  }
  trace.push({q,e,k,M:N,yes})
  active=no
}
assert.deepEqual(active,core)
assert.equal(N,2027025n)
for(const [p,m] of core){
  assert(m>1 && !f.has(p))
  f.set(p,1)
}
assert.equal(f.size,575)
for(const [p,m] of rows) assert(f.get(p)%m!==0)
let visits=0,tests=0,ones=[],tight=0
const counts=[]
for(let i=trace.length-1;i>=0;--i){
  const {q,e,k,M,yes}=trace[i]
  assert.equal(N,M)
  let allowed=0
  for(let t=0;t<q;++t){
    const n=M*BigInt(t)
    let hits=0
    for(const [p,m] of yes){
      if(Number(n%BigInt(m))===f.get(p))++hits
      ++tests
    }
    assert.equal(hits,(1<=t && t<=k)?1:0)
    if(hits===0)++allowed
    ++visits
  }
  assert.equal(allowed,q-k)
  ++tight
  if(allowed===1)ones.push({deletion_index:i,q,e,k,only_digit:0})
  N*=BigInt(q)
  counts.push([i,q,k,allowed])
}
assert.equal(N,BigInt(src.match(/def period : Nat := (\d+)/)[1]))
const targets=rows.map(([p])=>[p,f.get(p)])
const sha=x=>createHash("sha256").update(JSON.stringify(x)).digest("hex")
console.log(JSON.stringify({source_blob:blob,scope:"exact one-parent sharpness only",zero_history_safe:true,simultaneously_tight_steps:tight,prime_keys:f.size,digits_checked:visits,row_digit_tests:tests,one_digit_stages:ones.reverse(),ordered_targets_sha256:sha(targets),restoration_counts_sha256:sha(counts)},null,2))
