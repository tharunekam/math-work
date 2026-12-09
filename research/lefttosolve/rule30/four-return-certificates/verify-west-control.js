'use strict'
// node verify-west-control.js
function forward(w,b,s) {
  const m=2**w-1, x=s&m, y=s>>>w
  const a=(x^(((x|y)<<1)|b))&m
  return a|(((y^(a|(y<<1)|b))&m)<<w)
}
function inverse(w,b,s) {
  let a=0,y=0,wa=0,wb=b
  for (let j=0;j<w;j++) {
    const first=(s>>>j)&1, second=(s>>>(w+j))&1
    const oldA=first^(wa|wb), oldB=second^(first|wb)
    a|=oldA<<j;y|=oldB<<j
    wa=oldA;wb=oldB
  }
  return a|(y<<w)
}
function radius(maps) {
  const n=maps[0].length,dist=new Int16Array(n).fill(-1),q=new Uint32Array(n)
  let used=1
  dist[0]=0
  for (let j=0;j<used;j++) for (const map of maps) {
    const t=map[q[j]]
    if (dist[t]<0) {dist[t]=dist[q[j]]+1;q[used++]=t}
  }
  if (used!==n) throw Error('unreachable')
  return dist[q[used-1]]
}
function firstFull(maps,bound) {
  const n=maps[0].length, words=Math.ceil(n/32)
  let current=new Uint32Array(n*words),next=new Uint32Array(n*words),previous=[0,1]
  for (let u=0;u<n;u++) current[u*words+(u>>>5)]|=1<<(u&31)
  for (let d=1;d<=bound;d++) {
    let missing=null
    for (let u=0;u<n;u++) {
      const a=maps[0][u]*words,b=maps[1][u]*words
      for (let j=0;j<words;j++) {
        const bits=(current[a+j]|current[b+j])>>>0
        next[u*words+j]=bits
        const full=j===words-1 && n%32 ? 2**(n%32)-1 : 0xffffffff
        if (missing===null && bits!==full) {
          const absent=(full&~bits)>>>0
          missing=[u,32*j+31-Math.clz32((absent&-absent)>>>0)]
        }
      }
    }
    if (missing===null) return {firstAllPairs:d,missingAtPreviousLength:previous}
    previous=missing
    const tmp=current;current=next;next=tmp
  }
  throw Error('full relation exceeds through-zero bound')
}
function verify() {
  const tables=[]
  for (let w=1;w<=10;w++) {
    const n=4**w, f=[new Uint32Array(n),new Uint32Array(n)],g=[new Uint32Array(n),new Uint32Array(n)]
    for (let s=0;s<n;s++) {
      for (let b=0;b<2;b++) {
        f[b][s]=forward(w,b,s);g[b][s]=inverse(w,b,s)
        if (inverse(w,b,f[b][s])!==s || forward(w,b,g[b][s])!==s) throw Error('inverse')
      }
      const rootA=s&1,rotated=s^1^((rootA^1)<<w)
      if (forward(w,1,g[0][s])!==rotated) throw Error('first-site action')
    }
    const fromZero=radius(f),toZero=radius(g)
    const row={width:w,states:n,fromZero,toZero,viaZero:fromZero+toZero}
    if (w<=7) Object.assign(row,firstFull(f,row.viaZero))
    tables.push(row)
  }
  return tables
}
if (typeof module!=='undefined' && require.main===module) console.log(JSON.stringify(verify(),null,2))
