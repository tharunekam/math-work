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

function oneSpreadPhysical(matrix, cap, selected=0, anchor=null){
 const layers=matrix.length, columns=matrix[0].length, indices=Array.from({length:layers},(_,i)=>i), points=11*layers
 const profiles=c11Shapes(matrix),canonical=m=>{let u=m,b=m;for(let i=1;i<11;i++){u=((u<<1)&2047)|(u>>10);b=Math.min(b,u)}return b},shape=r=>r.reduce((s,i)=>s|1<<i,0)
 const canonicalProfile=(a,lambda)=>a.map(r=>canonical(shape(r.map(x=>(x*lambda)%11)))).join(',')
 const pairScore=(i,j)=>matrix[i].reduce((s,k,h)=>s+(k*matrix[j][h])**2,0)
 const pairs=[];for(let i=0;i<layers;i++)for(let j=0;j<i;j++)pairs.push([i,j,pairScore(i,j)])
 pairs.sort((a,b)=>b[2]-a[2]||profiles[a[0]].length-profiles[b[0]].length)
 const [first,second]=anchor??pairs[0],order=[first,second]
 while(order.length<layers){
   const rest=indices.filter(i=>!order.includes(i))
   const score=i=>order.reduce((s,j)=>s+pairScore(i,j),0)
   rest.sort((a,b)=>score(b)-score(a));order.push(rest[0])
 }
 const known=new Set,roots=[]
 for(let k=0;k<profiles[first].length;k++){
   const a=profiles[first][k],s=canonicalProfile(a,1)
   if(known.has(s))continue
   roots.push(k);for(let lambda=1;lambda<11;lambda++)known.add(canonicalProfile(a,lambda))
 }
 const masks=new Int16Array(2048*11)
 for(let u=0;u<2048;u++){let b=u;for(let e=0;e<11;e++){masks[u*11+e]=b;b=((b<<1)&2047)|(b>>10)}}
 const allowed=new Map, pop=new Int8Array(2048)
 for(let m=1;m<2048;m++)pop[m]=pop[m&(m-1)]+1
 function allowedFor(mask){if(allowed.has(mask))return allowed.get(mask);const tab=new Uint16Array(2048);tab[0]=2047;const ban=Array(11).fill(0);for(let j=0;j<11;j++)for(let d=0;d<11;d++)if(masks[11*mask+d]>>j&1)ban[j]|=1<<d;for(let u=1;u<2048;u++)tab[u]=tab[u&(u-1)]&~ban[31-Math.clz32(u&-u)];allowed.set(mask,tab);return tab}
 const relative=(A,B)=>{let m=0;for(const x of A)for(const y of B){const c=1<<((11+y-x)%11);if(m&c)return -1;m|=c}return m}
 const origin=Array(layers),profile=Array(layers),layerCounts=Array(layers+1).fill(0),rowCounts=Array(layers+1).fill(0)
 let nodes=0,hit=null,stopped=false
 function search(level){
   if(stopped||hit)return
   layerCounts[level]++
   if(level===layers){
     const blocks=[indices.map(i=>11*i)]
     for(let b=0;b<columns;b++)blocks.push(profiles.flatMap((ls,i)=>ls[profile[i]][b].map(x=>11*i+(x+origin[i][b])%11)))
     const counts=new Uint8Array(points*points)
     for(const row of blocks)for(let t=0;t<11;t++){
       const B=row.map(x=>x-x%11+(x+t)%11)
       for(const a of B)for(const b of B)counts[points*a+b]++
     }
     for(let i=0;i<points;i++)for(let j=0;j<=i;j++)if(counts[points*i+j] !== (i===j?(points-1)/(layers-1):1))throw Error('invalid physical table')
     hit=blocks;return
   }
   const j=order[level], earlier=order.slice(0,level)
   for(let s=0;s<profiles[j].length&&!stopped&&!hit;s++){
     profile[j]=s;const proposed=profiles[j][s],variables=Array(columns);let bad=false, freeRows=0
     for(let b=0;b<columns;b++)if(proposed[b].length){
       const neighbors=[]
       for(const i of earlier)if(matrix[i][b]){
         const m=relative(profiles[i][profile[i]][b],proposed[b])
         if(m<0){bad=true;break}
         neighbors.push([i,m,origin[i][b],allowedFor(m)])
       }
       if(bad)break
       if(neighbors.length){variables[b]=neighbors;freeRows|=1<<b}
     }
     if(bad)continue
     const positions=new Int8Array(columns),used=Array(layers).fill(1)
     function setRows(left){
       if(++nodes>cap){stopped=true;return}
       rowCounts[level]++
       if(!left){origin[j]=positions;search(level+1);return}
       let best=-1,possible=0,bestSize=12
       for(let bits=left;bits;bits&=bits-1){
         const b=31-Math.clz32(bits&-bits),N=variables[b]
         let options=2047
         for(let k=0;k<N.length;k++){const v=N[k];options&=masks[11*v[3][used[v[0]]]+v[2]]}
         if(!options)return
         if(pop[options]<bestSize){bestSize=pop[options];possible=options;best=b}
       }
       const N=variables[best],rem=left^(1<<best)
       for(let z=possible;z;z&=z-1){if(stopped||hit)return
         const t=31-Math.clz32(z&-z);positions[best]=t
         for(let k=0;k<N.length;k++){const v=N[k];used[v[0]]^=masks[11*v[1]+(t-v[2]+11)%11]}
         setRows(rem)
         for(let k=0;k<N.length;k++){const v=N[k];used[v[0]]^=masks[11*v[1]+(t-v[2]+11)%11]}
       }
     }
     setRows(freeRows)
   }
 }
 for(const k of (selected===null?roots:[roots[selected]])){
   profile[first]=k;origin[first]=new Int8Array(columns);search(1)
   if(stopped||hit)break
 }
 return{order,rootChoices:roots.length,nodes,stopped,layerCounts,rowCounts,hit}
}
const count=pairNumbers11()
const [mode='search',lowText,highText]=process.argv.slice(2)
if(mode==='calibrate'){
  const m=Array.from({length:3},()=>Array(15).fill(0))
  for(let i=0;i<3;i++)for(let j=0;j<5;j++){m[i][5*i+j]=2;m[(i+1)%3][5*i+j]=1}
  const result=oneSpreadPhysical(m,300000,0)
  assert(result.hit&&!result.stopped)
  console.log(JSON.stringify(result))
}else{
  const raw=[0,1,2,3].flatMap(i=>JSON.parse(readFileSync(new URL('../matrices-'+i+'.json',import.meta.url))))
  const models=raw.map(s=>s.split('/').map(t=>Array.from(t,Number))).filter(m=>
    m.every(r=>r.includes(3))&&!m[0].some((_,j)=>m.every(r=>r[j]===1)))
  assert.equal(models.length,565)
  const ranked=models.map((m,i)=>[i,...rankC11(m)]).sort((a,b)=>a[1]-b[1])
  const lo=Number(lowText||0),hi=Number(highText||ranked.length)
  for(const [index,anchors,first,second]of ranked.slice(lo,hi)){
    if(mode==='input'){console.log([index,6,12,first,second,...models[index].flat()].join(' '));continue}
    const z=oneSpreadPhysical(models[index],Infinity,null,[first,second])
    assert(!z.stopped)
    if(z.hit){console.log(JSON.stringify({index,blocks:z.hit}));break}
    console.log(JSON.stringify({index,anchors,first,second,order:z.order,nodes:z.nodes,stopped:z.stopped,layers:z.layerCounts,rows:z.rowCounts}))
  }
}
