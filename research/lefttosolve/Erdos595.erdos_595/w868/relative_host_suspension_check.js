// Independent finite regression; not a Lean verdict.
function regression(){
 const assert=(v,m)=>{if(!v)throw Error(m)};
 const key=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 function graph(n,old,rows){
  let N=n;const E=new Set(old.map(e=>key(...e))),want=new Set(),baseE=new Set(E);
  const newV=()=>N++,edge=(a,b)=>{assert(a!==b,"loop");E.add(key(a,b))};
  const tri=(a,b,c)=>{assert(new Set([a,b,c]).size===3,"degenerate");[a,b,c]=[a,b,c].sort((x,y)=>x-y);want.add(`${a},${b},${c}`);edge(a,b);edge(a,c);edge(b,c)};
  for(const row of rows){
   // Use distinct abstract local slot vertices, even if their host images agree.
   const m=row.length,R=4*m,localToGlobal=[],retained=new Set();
   for(let i=0;i<m;i++){let [a,b]=old[row[i]];localToGlobal.push(a,b,newV(),newV());retained.add(key(4*i,4*i+1))}
   localToGlobal.push(newV(),newV());
   const mid=new Map();
   const split=(a,b)=>{let k=key(a,b);if(retained.has(k))return [];if(!mid.has(k))mid.set(k,newV());return [mid.get(k)]};
   for(let apex of [R,R+1])for(let j=0;j<R;j++){
    let t=[apex,j,(j+1)%R],C=newV(),boundary=[];
    for(let i=0;i<3;i++)boundary.push(localToGlobal[t[i]],...split(t[i],t[(i+1)%3]));
    for(let i=0;i<boundary.length;i++)tri(C,boundary[i],boundary[(i+1)%boundary.length]);
   }
  }
  function actual(edges,n){let A=Array.from({length:n},()=>new Set());for(let k of edges){let[a,b]=k.split(",").map(Number);A[a].add(b);A[b].add(a)}
   let T=[];for(let a=0;a<n;a++)for(let b of A[a])if(b>a)for(let c of A[b])if(c>b&&A[a].has(c))T.push([a,b,c]);return {A,T}}
  const B=actual(baseE,n),G=actual(E,N);
  for(const t of B.T)want.add(t.join(","));
  assert(want.size===G.T.length&&G.T.every(t=>want.has(t.join(","))),"triangle mismatch");
  assert(G.T.length===B.T.length+46*rows.reduce((a,z)=>a+z.length,0),"face count");
  for(const [a,b,c] of G.T)for(let d of G.A[a])if(d!==b&&d!==c&&G.A[b].has(d)&&G.A[c].has(d))assert(Math.max(a,b,c,d)<n,"new K4");
  assert([...E].filter(k=>k.split(",").every(x=>+x<n)).length===baseE.size,"old not induced");
  return {B:B.T,G:G.T};
 }
 function kernel(T,p){
  const basis=new Map();let rank=0;
  for(const [a,b,c] of T){
   let v=new Map([[key(a,b),1],[key(a,c),p-1],[key(b,c),1]]);
   while(v.size){
    let pivot=[...v.keys()].sort()[0],f=v.get(pivot);
    if(!basis.has(pivot)){let inv=1;while(f*inv%p!==1)inv++;for(let[k,x]of v)v.set(k,x*inv%p);basis.set(pivot,v);rank++;break}
    for(let[k,x]of basis.get(pivot)){let y=((v.get(k)||0)-f*x)%p;y=(y+p)%p;if(y)v.set(k,y);else v.delete(k)}
   }
  }return T.length-rank;
 }
 const hosts=[
  [4,[[0,1],[1,2],[2,3]]],
  [3,[[0,1],[1,2],[0,2]]],
  [4,[[0,1],[0,2],[0,3]]],
  [6,[[0,1],[2,3],[4,5]]],
  [4,[[0,1],[0,2],[1,2],[0,3],[1,3]]],
  [6,[[0,2],[0,3],[0,4],[0,5],[1,2],[1,3],[1,4],[1,5],[2,4],[2,5],[3,4],[3,5]]]
 ];
 let instances=0,triangleChecks=0,deletions=0,rankChecks=0;
 const subsets=Array.from({length:7},(_,i)=>[0,1,2].filter(j=>(i+1)&(1<<j)));
 for(const [n,old] of hosts)for(const a of subsets)for(const b of subsets){
  const rows=[a,b],{B,G}=graph(n,old,rows);instances++;triangleChecks+=G.length;
  for(let mask=0;mask<8;mask++){
   let D=new Set(old.slice(0,3).filter((e,i)=>mask&(1<<i)).map(e=>key(...e)));
   const survives=([a,b,c])=>!D.has(key(a,b))&&!D.has(key(a,c))&&!D.has(key(b,c));
   const T=G.filter(survives),U=B.filter(survives),k=rows.filter(row=>row.every(i=>!(mask&(1<<i)))).length;deletions++;
   for(let p of [2,3,5]){assert(kernel(T,p)===kernel(U,p)+k,"relative rank mismatch");rankChecks++}
  }
 }
 return {instances,triangleChecks,deletions,rankChecks,fields:[2,3,5],failures:0};
}
console.log(JSON.stringify(regression()));
