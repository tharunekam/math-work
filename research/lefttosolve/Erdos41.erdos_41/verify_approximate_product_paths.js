// Independent finite regression, not a kernel proof. Run with Node.js.
const result=(function regression(){
 let seed=123456789;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n}
 const counts={rows:0,graphs:0,paths:0,path_labels:0,anchor_labels:0,capacity_checks:0,exact_cycle_checks:0}
 function check(ok,msg){if(!ok)throw Error(msg)}
 function b3(a){const seen=new Set();for(let i=0;i<a.length;i++)for(let j=i;j<a.length;j++)for(let k=j;k<a.length;k++){let s=a[i]+a[j]+a[k];if(seen.has(s))return false;seen.add(s)}return true}
 function row(n){const a=[0];while(a.length<n){let x=a[a.length-1]+1+rnd(13);while(!b3([...a,x]))x++;a.push(x)}return a}
 function inspect(edges,P,Q,W,anchors){
  const m=P.length,n=Q.length,E=edges.length,H=anchors.length?Math.max(...anchors):0;
  check(b3([...anchors,...edges.map(e=>e.x)]),"B3 input");check(new Set(edges.map(e=>e.x)).size===E,"labels unique")
  const dl=Array(m).fill(0),dr=Array(n).fill(0),mult=Array.from({length:m},()=>Array(n).fill(0));let L=0;
  for(const e of edges){check(Math.abs(e.x-P[e.u]-Q[e.v])<=W,"edge approximation");dl[e.u]++;dr[e.v]++;L=Math.max(L,++mult[e.u][e.v])}
  const labs=new Set();let total=0;
  for(const b of edges)for(const a of edges)if(a.v===b.v&&a.u!==b.u)for(const c of edges)if(c.u===b.u&&c.v!==b.v){
   const s=a.x-b.x+c.x;check(Math.abs(s-P[a.u]-Q[c.v])<=3*W,"path arithmetic");check(!labs.has(s),"path collision");labs.add(s);total++
  }
  let formula=0;for(const e of edges)formula+=(dl[e.u]-mult[e.u][e.v])*(dr[e.v]-mult[e.u][e.v]);
  check(total===formula,"path count");check(total<=(6*W+1)*m*n,"path capacity");counts.paths+=total;counts.path_labels+=labs.size;counts.capacity_checks+=2
  if(E>=8*L*Math.max(m,n)&&E>0)check(E**3<=128*m*n*total,"pruning lower bound");counts.capacity_checks++
  if(anchors.length){
   for(const side of ["u","v"]){
    let set=new Set(),pairs=0;const K=side==="v"?m:n;
    for(let i=0;i<E;i++)for(let j=i+1;j<E;j++)if(edges[i][side]===edges[j][side]){
     let a=edges[i],b=edges[j];if(a.x>b.x)[a,b]=[b,a];const d=b.x-a.x;let ctr=side==="v"?P[b.u]-P[a.u]:Q[b.v]-Q[a.v];
     check(Math.abs(d-ctr)<=2*W,"pair difference");pairs++;
     for(const p of anchors){const z=d+p;check(!set.has(z),"anchor collision");set.add(z)}
    }
    check(pairs*anchors.length<=K*K*(4*W+H+1),"anchor capacity");
    const deg=side==="v"?dr:dl;check(pairs===deg.reduce((s,d)=>s+d*(d-1)/2,0),"pair count");counts.anchor_labels+=set.size;counts.capacity_checks+=2
   }
  }
  counts.graphs++
 }
 for(let j=0;j<60;j++){
  const a=row(9+rnd(8));counts.rows++;
  for(let k=0;k<15;k++){
   const h=1+rnd(4),anchors=a.slice(0,h),tail=a.slice(h),m=2+rnd(5),n=2+rnd(6);
   const P=Array.from({length:m},(_,i)=>i*(1+rnd(12))),Q=Array.from({length:n},(_,i)=>i*(1+rnd(12)));
   const edges=tail.map(x=>({x,u:rnd(m),v:rnd(n)}));
   const W=Math.max(...edges.map(e=>Math.abs(e.x-P[e.u]-Q[e.v])));
   inspect(edges,P,Q,W,anchors)
  }
 }
 // Exact independent factors. For all 3x3 bipartite graphs,
 // ordinary triple uniqueness is equivalent to excluding C4 and C6.
 const P=[1,4,16],Q=[64,256,1024];
 for(let mask=0;mask<512;mask++){
  const E=[];for(let i=0;i<9;i++)if(mask&(1<<i)){let u=Math.floor(i/3),v=i%3;E.push({u,v,x:P[u]+Q[v]})}
  let short=false;
  for(let u=0;u<3;u++)for(let w=u+1;w<3;w++){
   let c=0;for(let v=0;v<3;v++)if((mask&(1<<(3*u+v)))&&(mask&(1<<(3*w+v))))c++;
   if(c>=2)short=true
  }
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)if(b!==a){let c=3-a-b;let bits=[[0,a],[1,a],[1,b],[2,b],[2,c],[0,c]];if(bits.every(([u,v])=>mask&(1<<(3*u+v))))short=true}
  check(b3(E.map(e=>e.x))===!short,"cycle characterization");counts.exact_cycle_checks++;
  if(!short&&E.length)inspect(E,P,Q,0,[])
 }
 return counts
})();
console.log(JSON.stringify(result,null,2));
