function tenCensus(reverse=false) {
 const m=10,pairs=[],index=Array.from({length:m},()=>Array(m)),tr=[],onPair=[],cover=[]
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++){index[i][j]=index[j][i]=pairs.length;pairs.push([i,j]);onPair.push([])}
 const ix=(a,b)=>index[a][b],need=new Int8Array(pairs.length).fill(1),used=new Uint8Array(120)
 for(const [i,j]of [[0,1],[0,2],[0,3],[4,5],[6,7],[8,9]])need[ix(i,j)]=2
 for(let i=0;i<m;i++)for(let j=i+1;j<m;j++)for(let k=j+1;k<m;k++){
   const p=[ix(i,j),ix(i,k),ix(j,k)],T=tr.length;tr.push(p);for(const q of p)onPair[q].push(T)
 }
 let nodes=0,solutions=0;const representatives=[],unique=new Set()
 const permute=a=>a.length===0?[[]]:a.flatMap((v,i)=>permute(a.filter((_,j)=>j!==i)).map(w=>[v,...w]))
 const triIndex=new Map();let num=0;for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let k=j+1;k<10;k++)triIndex.set([i,j,k].join(','),num++)
 const actions=[]
 for(const leaves of permute([1,2,3]))for(const ps of permute([0,1,2]))for(let sw=0;sw<8;sw++){
   const p=[0,...leaves];for(let j=0;j<3;j++){const a=4+2*ps[j],b=(sw>>j)&1;p.push(a+b,a+1-b)}
   actions.push([...triIndex.keys()].map(q=>triIndex.get(q.split(',').map(i=>p[Number(i)]).sort((a,b)=>a-b).join(','))))
 }
 function legal(T){const p=tr[T];return !used[T]&&need[p[0]]&&need[p[1]]&&need[p[2]]}
 function change(T,delta){for(const i of tr[T])need[i]+=delta;used[T]=delta===-1?1:0}
 function walk(){
   nodes++
   let which=-1,best=100,opts=null
   for(let i=0;i<need.length;i++)if(need[i]){
     const candidates=onPair[i].filter(legal),v=candidates.length,k=need[i],ways=k===1?v:v*(v-1)/2
     if(ways===0)return
     if(ways<best||(reverse&&ways===best)){best=ways;which=i;opts=candidates}
   }
   if(which<0){if(cover.length!==17)throw Error('incorrect cover size');solutions++;const key=cover.slice().sort((a,b)=>a-b).join(',')
     if(!unique.has(key)){
       const orbit=new Set(actions.map(p=>cover.map(z=>p[z]).sort((a,b)=>a-b).join(',')))
       const canonical=[...orbit].sort()[0]
       for(const z of orbit)unique.add(z)
       representatives.push({word:canonical,orbit:orbit.size,automorphisms:actions.length/orbit.size})
     }
     return}
   const k=need[which]
   for(let p=0;p<opts.length;p++){const a=opts[p];change(a,-1);cover.push(a)
     if(k===1)walk()
     else for(let q=p+1;q<opts.length;q++){const b=opts[q];if(!legal(b))continue;change(b,-1);cover.push(b);walk();cover.pop();change(b,1)}
     cover.pop();change(a,1)
   }
 }
 walk()
 if(unique.size!==solutions)throw Error('orbit closure')
 representatives.sort((a,b)=>a.word.localeCompare(b.word))
 return {m,nodes,solutions,classes:representatives.length,pattern_relabellings:10*84*15,labelled_extremizers:solutions*10*84*15,representatives}
}
for(const v of [false,true]) console.log(JSON.stringify(tenCensus(v)));
