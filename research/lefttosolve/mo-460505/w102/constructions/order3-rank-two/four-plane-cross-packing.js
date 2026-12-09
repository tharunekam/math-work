// Exact four-plane saturation obstruction; standard JavaScript BigInt.
function verify(){
const mod=x=>((x%3)+3)%3, digits=(x,n)=>Array.from({length:n},(_,i)=>Math.floor(x/3**i)%3), label=v=>v.reduceRight((a,b)=>3*a+b,0)
const V=Array.from({length:729},(_,i)=>digits(i,6)), W=V.slice(0,243).map(v=>v.slice(0,5))
const sub=V.map(a=>V.map(b=>label(a.map((x,i)=>mod(x-b[i])))))
const neg=V.map(a=>label(a.map(x=>mod(-x)))), dir=x=>Math.min(x,neg[x])
const proj=W.map(a=>label([a[0],a[1],a[3],a[4]]))
const P=Array.from({length:81},(_,i)=>digits(i,4))
const g=W.map(v=>label([v[0],mod(v[1]+v[0]),mod(v[2]+v[1]),v[3],mod(v[4]+v[3])]))
const orbits=[],seen=new Set()
for(let i=0;i<243;i++)if((W[i][0]||W[i][3])&&!seen.has(i)){let o=[i,g[i],g[g[i]]];if(new Set(o).size!==3||g[o[2]]!==i)throw Error("orbit");o.forEach(x=>seen.add(x));orbits.push(o)}
if(orbits.length!==72)throw Error("projected orbit count")
const reps=[[1,4,16,27,108,432,28,112,448],[1,4,16,27,108,432,57,228,642],[1,4,16,27,108,432,60,240,636],[1,4,16,27,108,432,68,236,647],[1,4,16,27,108,432,88,343,589],[1,4,16,27,108,432,91,337,592],[1,4,16,27,108,432,149,317,485],[1,4,16,82,328,583,83,332,590]]
function sidon(K){let D=new Set();for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){let d=dir(sub[K[i]][K[j]]);if(d===0||D.has(d))return false;D.add(d)}return true}
function rank(K){let span=new Set([0]);for(let x of K.slice(1)){let d=sub[x][K[0]];if(span.has(d))continue;let L=[...span];for(let a of L){span.add(sub[a][d]);span.add(sub[a][neg[d]])}}return span.size>=243}
const G=V.map(v=>label([v[0],mod(v[1]+v[0]),mod(v[2]+v[1]),v[3],mod(v[4]+v[3]),mod(v[5]+v[4])]))
const di=new Int16Array(729).fill(-1);let E=0n,n=0;
for(let x=1;x<729;x++)if(dir(x)===x&&dir(G[x])!==x&&di[x]<0){for(let y of [x,dir(G[x]),dir(G[G[x]])])di[y]=n;if(!V[x][0]&&!V[x][3])E|=1n<<BigInt(n);n++}
function mask(K){let m=0n;for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){let k=di[dir(sub[K[i]][K[j]])];if(k<0)throw Error("fixed pair");m|=1n<<BigInt(k)}return m}
const pop=x=>{let n=0;while(x){x&=x-1n;n++}return n}
if(n!==120||pop(E)!==12)throw Error("direction orbit count")
let rows=[]
for(let i=0;i<8;i++)for(const [a,b] of [[1,0],[0,1],[1,1],[1,2]]){
 const [c,d]=a?[1,0]:[0,1]
 const A=reps[i].map(k=>{let v=V[k];return label([0,1,2].map(j=>mod(b*v[j]-a*v[j+3])).concat([0,1].map(j=>mod(c*v[j]+d*v[j+3]))))})
 if(new Set(A.map(x=>proj[x])).size!==9)throw Error("A projection")
 const C=orbits.map(o=>{let h=new Uint8Array(243);for(const x of A)for(const y of o)h[sub[x][y]]++;return h})
 let hist=[0,0,0,0], cand=new Map(), tested=0;
 for(let u=0;u<72;u++)for(let v=u+1;v<72;v++)for(let w=v+1;w<72;w++){
  tested++;let ok=true;for(let j=0;j<243;j++){let n=C[u][j]+C[v][j]+C[w][j];if(n===2||n>3){ok=false;break}}
  if(!ok)continue;
  const B=orbits[u].concat(orbits[v],orbits[w]);if(new Set(B.map(x=>proj[x])).size!==9)continue;
  const buckets=Array.from({length:243},()=>[])
  for(let x=0;x<9;x++)for(let y=0;y<9;y++)buckets[sub[A[x]][B[y]]].push([x,y])
  for(const L of buckets)if(L.length===3){const p=L.map(([x])=>P[proj[A[x]]]);if(p[0].every((x,j)=>mod(x+p[1][j]+p[2][j])===0)){ok=false;break}}
  if(!ok)continue;
  let h=new Uint8Array(243)
  for(let x=0;x<9;x++)for(let y=x+1;y<9;y++)if(++h[dir(sub[B[x]][B[y]])]>3)ok=false
  if(!ok)continue;hist[0]++
  let blocks=[new Set(),new Set()], count=0
  for(const L of buckets)if(L.length===3){count++;for(let j=0;j<2;j++)blocks[j].add(L.map(p=>p[j]).sort().join(""))}
  if(blocks.some(s=>s.size!==count))continue;hist[1]++;
  let bm=0n;for(let L of blocks[0]){let [x,y,z]=L.split("").map(Number);bm|=1n<<BigInt(x*81+y*9+z)}
  let found=false;
  for(let e=0;e<3;e++)for(let f=0;f<3;f++){
   const K=[];for(let j=0;j<3;j++){let z=[0,e,f][j];for(let l=0;l<3;l++){let x=B[3*j+l];K.push(x+243*z);z=mod(z+W[x][4])}if(z!==[0,e,f][j])throw Error("lift orbit")}
   if(!sidon(K)||!rank(K))continue;
   found=true;hist[3]++;let m=mask(K);if(pop(m)!==12)throw Error("Sidon mask")
   if(pop(m&E)===3)cand.set(m+":"+bm,[m,bm])
  }
  if(found)hist[2]++;
 }
 if(tested!==59640)throw Error("domain size")
 // Pairwise disjoint direction masks and disjoint forced blocks of A.
 // First replay uses increasing indices. A cut uses only a necessary count.
 let L=[...cand.values()], nodes=0;
 function dfs(L,k){nodes++;if(k===4)return true;if(L.length<4-k)return false;for(let j=0;j<L.length;j++){let [m,b]=L[j];if(dfs(L.slice(j+1).filter(([n,c])=>!(m&n)&&!(b&c)),k+1))return true}return false}
 const four=dfs(L,0);
 // Independent search order: a packing of four must exactly cover E.
 // At each step pick its least uncovered direction orbit and try all rows containing it.
 let nodes2=0;
 function cover(used,blocks,k){nodes2++;if(k===4)return (used&E)===E;let left=E&~used,bit=left&-left;if(!bit)return false;for(const [m,b] of L)if((m&bit)&&!(m&used)&&!(b&blocks)&&cover(used|m,blocks|b,k+1))return true;return false}
 const four2=cover(0n,0n,0);
 if(four||four2||four!==four2)throw Error("packing survivor: "+[i,a,b])
 rows.push([i,a,b,...hist,cand.size,nodes,nodes2])
}
return rows
}
const rows=verify();
if(typeof console!=="undefined")for(const row of rows)console.log(row.join(" "));
