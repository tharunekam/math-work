function verify(){
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const key=(a,b)=>a<b?`${a},${b}`:`${b},${a}`;
 const mod=(x,p)=>(x%p+p)%p;
 function rank(columns,n,p){let basis=new Map();for(const col of columns){let a=col.slice();for(let i=0;i<n;i++){let x=mod(a[i],p);if(!x)continue;if(!basis.has(i)){let inv=1;while(mod(inv*x,p)!==1)inv++;for(let j=i;j<n;j++)a[j]=mod(a[j]*inv,p);basis.set(i,a);break}let b=basis.get(i);for(let j=i;j<n;j++)a[j]=mod(a[j]-x*b[j],p)}}return basis.size}
 let counts={graphs:0,triangles:0,palette_extensions:0,deletion_cases:0,kernel_checks:0,h1_checks:0,clique_checks:0};
 function test(A,extra=false){
  let J=A.length,I=A[0].length,V=1+3*J,E=new Map(),walks=[],rows=[];
  function add(a,b,c,r=-1){let k=key(a,b);assert(a!==b&&!E.has(k),"duplicate edge");E.set(k,{a:Math.min(a,b),b:Math.max(a,b),c,r});return k}
  for(let j=0;j<J;j++){let a=3*j+1;add(0,a,0);add(a,a+1,0);add(a+1,a+2,0);add(a+2,0,0)}
  for(let i=0;i<I;i++){let w=[];for(let j=0;j<J;j++){let a=3*j+1;for(let n=0;n<Math.abs(A[j][i]);n++)w.push(...(A[j][i]>0?[0,a,a+1,a+2]:[0,a+2,a+1,a]))}if(!w.length)w=[0,1,0,1];if(extra)w.push(0,1);walks.push(w);let m=w.length,a=V++,p=Array.from({length:m},()=>V++),t=Array.from({length:m},()=>V++),priv=[],bound=new Set();for(let k=0;k<m;k++){priv.push(add(a,p[k],0,i),add(p[k],w[k],0,i));let l=(k+1)%m;bound.add(key(w[k],w[l]));priv.push(add(t[k],a,1,i),add(t[k],p[k],1,i),add(t[k],p[l],1,i),add(t[k],w[k],0,i),add(t[k],w[l],1,i))}rows.push({priv,bound,m})}
  let adj=Array.from({length:V},()=>new Set());for(let {a,b} of E.values()){adj[a].add(b);adj[b].add(a)}
  let triangles=[];for(let a=0;a<V;a++)for(let b of adj[a])if(b>a)for(let c of adj[b])if(c>b&&adj[a].has(c)){let ks=[key(a,b),key(b,c),key(a,c)],es=ks.map(k=>E.get(k));let rs=new Set(es.filter(e=>e.r>=0).map(e=>e.r));assert(rs.size===1,"cross row or host triangle");for(let d of adj[a])assert(!(d!==b&&d!==c&&adj[b].has(d)&&adj[c].has(d)),"new K4");counts.clique_checks++;triangles.push({ks,r:[...rs][0]})}
  assert(triangles.length===rows.reduce((s,r)=>s+5*r.m,0),"triangle count");counts.graphs++;counts.triangles+=triangles.length;
  let host=[...E].filter(([k,e])=>e.r<0).map(([k])=>k);
  for(let mask=0;mask<2**host.length;mask++){let hc=new Map(host.map((k,j)=>[k,(mask>>j)&1]));for(let t of triangles){let cs=t.ks.map(k=>hc.has(k)?hc.get(k):E.get(k).c);assert(cs.some(c=>c!==cs[0]),"palette")}counts.palette_extensions++}
  let cases=[[],...host.map(k=>[k]),...rows.map(r=>[r.priv[0]]),[...rows.map(r=>r.priv[1])]];
  for(let ds of cases){let D=new Set(ds),edges=[...E.keys()].filter(k=>!D.has(k)),ix=new Map(edges.map((k,i)=>[k,i]));let ts=triangles.filter(t=>t.ks.every(k=>!D.has(k)));let cols=ts.map(t=>{let c=Array(edges.length).fill(0);t.ks.forEach((k,i)=>c[ix.get(k)]=i===2?-1:1);return c});let intact=rows.map((r,i)=>i).filter(i=>![...rows[i].priv,...rows[i].bound].some(k=>D.has(k)));let ac=intact.map(i=>A.map(r=>r[i]));let parent=Array.from({length:V},(_,i)=>i);function root(i){while(parent[i]!==i)i=parent[i];return i}for(let k of edges){let {a,b}=E.get(k);parent[root(a)]=root(b)}let components=new Set(parent.map((_,i)=>root(i))).size;
   for(let p of [2,3,5]){let rk=rank(cols,edges.length,p),want=intact.length-rank(ac,J,p);assert(ts.length-rk===want,"kernel deletion");counts.kernel_checks++;if(!ds.length){assert(edges.length-V+components-rk===J-rank(ac,J,p),"H1");counts.h1_checks++}}counts.deletion_cases++;
  }
 }
 for(let n=0;n<81;n++){let z=n,a=[];for(let k=0;k<4;k++){a.push(z%3-1);z=Math.floor(z/3)}test([a.slice(0,2),a.slice(2)])}
 for(let a=0;a<=3;a++)for(let b=0;b<=3;b++)test([[a,b]],true);
 test([[2,0],[0,3]]);test([[2,3]],true);
 return counts;
}
console.log(JSON.stringify(verify(),null,2));
