import assert from 'node:assert/strict'
import {readFileSync} from 'node:fs'

function c11Shapes(M) {
 const perm=x=>x.length?x.flatMap((v,j)=>perm(x.filter((_,k)=>j!==k)).map(u=>[v,...u])):[[]]
 const Q=[], seen=new Set
 for(let a=1;a<11;a++)for(let b=1;b<a;b++){
   const t=[0,b,a],d=[a,b,a-b].map(x=>Math.min(x,11-x));if(new Set(d).size!==3)continue
   const normal=t.map(v=>t.map(x=>(x-v+11)%11).sort((i,j)=>i-j)).sort((u,v)=>u[1]-v[1]||u[2]-v[2])[0]
   if(seen.has(normal.join()))continue
   seen.add(normal.join());Q.push([normal,[1,2,3,4,5].filter(x=>!d.includes(x))])
 }
 return M.map(R=>{
   const choices=R.includes(3)?Q.flatMap(([T,d])=>perm(d).map(D=>({T,D}))):perm([1,2,3,4,5]).map(D=>({T:[],D}))
   return choices.map(({T,D})=>{let h=0;return R.map(z=>z===0?[]:z===1?[0]:z===2?[0,D[h++]]:T)})
 })
}

function pairNumbers11(){
 const rotate=Array.from({length:2048},(_,m)=>((m<<1)&2047)|(m>>10)),normal=new Int16Array(2048),size=new Int8Array(2048),factorial=[1]
 for(let i=1;i<=11;i++)factorial.push(i*factorial[i-1])
 for(let m=0;m<2048;m++){let x=m,least=m;for(let i=1;i<11;i++){x=rotate[x];least=Math.min(least,x)}normal[m]=least;for(x=m;x;x&=x-1)size[m]++}
 const cache=new Map,local=new Map,obj=new WeakMap
 const id=r=>{if(!obj.has(r))obj.set(r,r.reduce((s,c)=>s|1<<c,0));return obj.get(r)}
 function count(A,B){
    const rect=[]
    for(let h=0;h<12;h++)if(A[h].length*B[h].length>1){
      const k=id(A[h])*2048+id(B[h]);let w=local.get(k)
      if(w===undefined){w=0;for(const x of A[h])for(const y of B[h]){const q=1<<((y-x+11)%11);if(w&q){w=-1;break}w|=q}if(w>=0)w=normal[w];local.set(k,w)}
      if(w<0)return 0;rect.push(w)
    }
    rect.sort((a,b)=>b-a);const key=rect.join(',');if(cache.has(key))return cache.get(key)
    if(!rect.length)return factorial[10]
    function rec(i,m){if(i===rect.length)return 1
      let s=0,x=rect[i];for(let j=0;j<11;j++,x=rotate[x])if(!(m&x))s+=rec(i+1,m|x);return s}
    const singles=10-rect.reduce((s,m)=>s+size[m],0)
    if(singles<0)throw Error('too many rectangles')
    const n=factorial[singles+1]*rec(1,rect[0]);cache.set(key,n);return n
 }
 return count
}

function rankC11(M){const V=c11Shapes(M),scores=[];const keys=V.map((P,i)=>{const known=new Set,rs=[];const normal=(r,k)=>{const Z=r.map(x=>x*k%11);return Z.length?Math.min(...Z.map(t=>Z.reduce((s,x)=>s|1<<((x-t+11)%11),0))):0};for(const [a,x]of P.entries()){const key=x.map(r=>normal(r,1)).join();if(known.has(key))continue;rs.push(a);for(let k=1;k<11;k++)known.add(x.map(r=>normal(r,k)).join());}return rs});for(let i=0;i<6;i++)for(let j=0;j<i;j++){let n=0;for(const a of keys[i])for(const b of V[j])n+=count(V[i][a],b);scores.push([n,i,j]);}scores.sort((a,b)=>a[0]-b[0]);return scores[0]}

const count=pairNumbers11()
const raw=[0,1,2,3].flatMap(i=>JSON.parse(readFileSync(new URL('../matrices-'+i+'.json',import.meta.url))))
const requested=Number(process.argv[2]??1)
const models=raw.map((s,i)=>[i,s.split('/').map(t=>Array.from(t,Number))]).filter(([i,m])=>
 m.filter(r=>!r.includes(3)).length===requested && !m[0].some((_,j)=>m.every(r=>r[j]===1)))
const ranked=models.map(([i,m])=>[i,...rankC11(m),m]).sort((a,b)=>a[1]-b[1])
for(const [i,a,f,g,m]of ranked)console.log([i,6,12,f,g,...m.flat()].join(' '))
