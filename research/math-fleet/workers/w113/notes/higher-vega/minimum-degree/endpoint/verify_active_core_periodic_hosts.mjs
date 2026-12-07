#!/usr/bin/env node
import assert from 'node:assert/strict'

const nbr = (w,i,j) => i<j ? w[i] === (w[j]+1)%3 : i>j && w[j] === (w[i]+1)%3
function checkCycle(n) {
  const found=[]
  for(let code=0;code<3**n;code++) {
    const w=Array.from({length:n},(_,i)=>Math.floor(code/3**i)%3)
    const g=w.map((_,i)=>w.map((_,j)=>j).filter(j=>nbr(w,i,j)))
    if(!g.every(v=>v.length===2)) continue
    const seen=new Set([0]); for(const v of seen) for(const j of g[v]) seen.add(j)
    if(seen.size===n) found.push(w.join(''))
  }
  return found.sort()
}
function host(n,sign,phimap) {
  const w=Array.from({length:n},(_,i)=>(3*n+sign*i)%3), edges=[]
  for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) if(nbr(w,i,j)) {
    assert([1,4].includes((5+phimap[i]-phimap[j])%5))
    edges.push([i,j])
  }
  return edges.length
}
function folds() {
  let tests=0
  for(let code=0;code<3**8;code++) {
    const w=Array.from({length:8},(_,i)=>Math.floor(code/3**i)%3)
    let orig=w.map((_,i)=>i), curr=orig.slice(), target=orig.slice()
    for(;;) {
      let found=false
      for(let a=0;a<curr.length && !found;a++) for(let b=a+1;b<curr.length;b++) {
        const u=curr[a],v=curr[b]
        if(w[u]!==w[v]) continue
        const dom=(u,v)=>curr.every(k=>!nbr(w,u,k)||nbr(w,v,k))
        const pair=dom(u,v)?[u,v]:dom(v,u)?[v,u]:null
        if(!pair) continue
        const [remove,replace]=pair
        target=target.map(j=>j===remove?replace:j)
        curr=curr.filter(j=>j!==remove)
        found=true
        break
      }
      if(!found) break
    }
    for(const i of orig) for(const j of orig) if(nbr(w,i,j)) {
      assert(nbr(w,target[i],target[j]))
      assert.equal(w[i],w[target[i]])
    }
    for(let j=2;j<curr.length;j++) assert.equal(new Set(curr.slice(j-2,j+1).map(i=>w[i])).size,3)
    tests++
  }
  return tests
}
const result={descending_host_edges:host(6,-1,[0,1,2,3,4,0]),
 ascending_host_edges:host(12,1,[0,1,4,0,3,4,2,3,1,2,0,1]),
 words_possibly_inducing_C5:checkCycle(5),words_possibly_inducing_C7:checkCycle(7),
 possible_C9:checkCycle(9),eight_letter_fold_tests:folds()}
assert.deepEqual(result.words_possibly_inducing_C5,['02102','10210','21021'])
assert.deepEqual(result.words_possibly_inducing_C7,['0120120','1201201','2012012'])
assert.deepEqual(result.possible_C9,[])
console.log(JSON.stringify(result,null,2))
