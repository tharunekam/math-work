// Exact distinct-stabilizer cross-correlation screen, no external dependencies.
// Coordinates x+27*y in F3[e]/(e^3)^2; the quotient drops digit 5.
function digits(x,n){let v=[];for(let i=0;i<n;i++){v.push(x%3);x=Math.floor(x/3)}return v}
function label(v){return v.reduceRight((a,b)=>3*a+b,0)}
function mod(x){return ((x%3)+3)%3}
const V=Array.from({length:729},(_,i)=>digits(i,6))
const W=V.slice(0,243).map(v=>v.slice(0,5))
const minus=W.map(a=>W.map(b=>label(a.map((x,i)=>mod(x-b[i])))))
const neg=W.map(a=>label(a.map(x=>mod(-x))))
const proj=W.map(a=>label([a[0],a[1],a[3],a[4]]))
const P=Array.from({length:81},(_,i)=>digits(i,4))
const g=W.map(v=>label([v[0],mod(v[1]+v[0]),mod(v[2]+v[1]),v[3],mod(v[4]+v[3])]))
const orbits=[], seen=new Set()
for(let i=0;i<243;i++)if((W[i][0]||W[i][3])&&!seen.has(i)){let o=[i,g[i],g[g[i]]];if(new Set(o).size!==3||g[o[2]]!==i)throw Error("orbit");o.forEach(x=>seen.add(x));orbits.push(o)}
if(orbits.length!==72)throw Error("domain")
const reps=[
[1,4,16,27,108,432,28,112,448],
[1,4,16,27,108,432,57,228,642],
[1,4,16,27,108,432,60,240,636],
[1,4,16,27,108,432,68,236,647],
[1,4,16,27,108,432,88,343,589],
[1,4,16,27,108,432,91,337,592],
[1,4,16,27,108,432,149,317,485],
[1,4,16,82,328,583,83,332,590]]
const rows=[]
for(let i=0;i<8;i++)for(const [a,b] of [[1,0],[0,1],[1,1],[1,2]]){
 const [c,d]=a?[1,0]:[0,1]
 const A=reps[i].map(k=>{let v=V[k];return label([0,1,2].map(j=>mod(b*v[j]-a*v[j+3])).concat([0,1].map(j=>mod(c*v[j]+d*v[j+3]))))})
 if(new Set(A.map(x=>proj[x])).size!==9)throw Error("A projection")
 const C=orbits.map(o=>{let h=new Uint8Array(243);for(const x of A)for(const y of o)h[minus[x][y]]++;return h})
 let hist=[0,0,0,0], tested=0
 for(let u=0;u<72;u++)for(let v=u+1;v<72;v++)for(let w=v+1;w<72;w++){
  tested++
  let ok=true;for(let j=0;j<243;j++){let n=C[u][j]+C[v][j]+C[w][j];if(n===2||n>3){ok=false;break}}
  if(!ok)continue;hist[0]++
  const B=orbits[u].concat(orbits[v],orbits[w]);if(new Set(B.map(x=>proj[x])).size!==9)continue;hist[1]++
  // Bucket matching A rows by shift; every triple must be noncollinear mod H.
  let buckets=Array.from({length:243},()=>[])
  for(const x of A)for(const y of B)buckets[minus[x][y]].push(x)
  for(const L of buckets)if(L.length===3){
    const p=L.map(x=>P[proj[x]])
    if(p[0].every((x,j)=>mod(x+p[1][j]+p[2][j])===0)){ok=false;break}
  }
  if(!ok)continue;hist[2]++
  let h=new Uint8Array(243)
  for(let x=0;x<9;x++)for(let y=x+1;y<9;y++){let j=minus[B[x]][B[y]];if(++h[Math.min(j,neg[j])]>3)ok=false}
  if(ok)hist[3]++
 }
 if(tested!==59640)throw Error("count")
 rows.push([i,a,b,...hist])
}
for(const r of rows)if((r[0]===4||r[0]===5)&&r[6]!==0)throw Error("unexpected survivor")
if(typeof console!=="undefined")for(const r of rows)console.log(r.join(" "))
