/* Exact finite regression only. Node.js, no external dependencies. */
const audit = function audit() {
 const pc=n=>{let k=0;while(n){n&=n-1;k++}return k};
 function* subs(m){for(let x=m;;x=(x-1)&m){yield x;if(!x)break}}
 const bits=m=>Array.from({length:32},(_,i)=>i).filter(i=>m&(1<<i));
 const stats={labelled_triangle_free_graphs:0,edges:0,critical_edges:0,critical_witnesses:0,hall_subset_checks:0,two_side_pool_checks:0,biclique_checks:0,edge_minimal_graphs:0,incidence_blocks:0,pointwise_incidence_checks:0,strict_example:null,sharp_example:null};
 function assert(x,msg){if(!x)throw Error(msg)}
 function process(n,N,examples=false){
  const all=(1<<n)-1,ind=[],rank=Array(1<<n).fill(0);
  function nb(m){let u=0;while(m){let b=m&-m;m^=b;u|=N[31-Math.clz32(b)]}return u}
  for(let m=0;m<=all;m++)if(!(m&nb(m)))ind.push(m);
  for(let m=0;m<=all;m++){let a=0;for(const i of ind)if(!(i&~m))a=Math.max(a,pc(i));rank[m]=a}
  const a=rank[all];
  let edgeCount=0,critCount=0;
  const critical=Array.from({length:n},()=>0);
  for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)if(N[u]&(1<<v)){
   edgeCount++;stats.edges++;
   // Direct rank computation after deleting exactly this edge, separate from witness formula.
   const nd=N.slice();nd[u]^=1<<v;nd[v]^=1<<u;
   let del=0;
   for(let s=0;s<=all;s++){let ok=true;for(let x=0;x<n;x++)if((s&(1<<x))&&(nd[x]&s)){ok=false;break}if(ok)del=Math.max(del,pc(s))}
   const W=all&~(N[u]|N[v]);assert((del>a)===(rank[W]===a-1),"critical equivalence");
   if(del===a)continue;
   assert(del===a+1,"one edge rank");critCount++;stats.critical_edges++;critical[u]|=1<<v;critical[v]|=1<<u;
   const Xall=N[v]&~(1<<u),Yall=N[u]&~(1<<v);
   const pairs=[];
   function matching(X,Y){if(!X||!Y)return 0;const b=X&-X;const x=31-Math.clz32(b);let best=matching(X^b,Y);for(const y of bits(Y&~N[x]))best=Math.max(best,1+matching(X^b,Y^(1<<y)));return best}
   for(const X of subs(Xall))for(const Y of subs(Yall)){
     const nu=matching(X,Y),bound=pc(X)+pc(Y)-nu,pool=W&(nb(X)|nb(Y));assert(rank[pool]>=bound,"exterior rank bound");pairs.push([X,Y,bound]);stats.two_side_pool_checks++;
     if(nu===0){assert(pc(X)+pc(Y)<=a-1,"biclique order");stats.biclique_checks++}
   }
   for(const T of ind)if(pc(T)===a-1&&!(T&~W)){
    stats.critical_witnesses++;
    for(const X of subs(Xall)){assert(pc(T&nb(X))>=pc(X),"left Hall");stats.hall_subset_checks++}
    for(const Y of subs(Yall)){assert(pc(T&nb(Y))>=pc(Y),"right Hall");stats.hall_subset_checks++}
    for(const [X,Y,b] of pairs)assert(pc(T&(nb(X)|nb(Y)))>=b,"joint witness");
   }
  }
  if(edgeCount===critCount){stats.edge_minimal_graphs++;
   for(const D of ind)if(D){const P=nb(D),t=pc(D),d=pc(P);if(!d)continue;
    let e=0,ss=0;const r=bits(D).map(u=>[u,pc(N[u])]);const c=bits(P).map(w=>[w,pc(N[w]&D)]);
    for(const [u,du] of r){e+=du;ss+=du*du;for(const [w,cw] of c)if(N[u]&(1<<w)){assert(du+cw<=d+1,"pointwise");stats.pointwise_incidence_checks++}}
    for(const [,cw] of c)ss+=cw*cw;
    assert(ss<=(d+1)*e,"square sum");assert(e*(d+t)<=t*d*(d+1),"density");stats.incidence_blocks++;
   }
  }
  return {n,rank:a,edgeCount,critCount,critical};
 }
 for(let n=0;n<=6;n++){
  const es=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)es.push([i,j]);
  for(let m=0;m<2**es.length;m++){
   const N=Array(n).fill(0);let tri=false;
   for(let k=0;k<es.length;k++)if(m&(1<<k)){let [i,j]=es[k];if(N[i]&N[j]){tri=true;break}N[i]|=1<<j;N[j]|=1<<i}
   if(!tri){stats.labelled_triangle_free_graphs++;process(n,N)}
  }
 }
 function graph(n,es){const N=Array(n).fill(0);for(const [u,v] of es){N[u]|=1<<v;N[v]|=1<<u}return N}
 const crown=[];for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(i!==j)crown.push([i,4+j]);
 const C=graph(8,crown);const c=process(8,C);assert(new Set(C).size===8&&C.every(x=>pc(x)===3),"incomparable crown");assert(c.critCount===0,"crown noncritical");
 let X=C[5]&~1,NB=0;for(const x of bits(X))NB|=C[x];assert(pc(X)===2&&pc(NB&~C[0])===1,"strict example");
 stats.strict_example={graph:"K4,4 minus perfect matching",rank:c.rank,edge_count:c.edgeCount,critical_edges:c.critCount,opposite_neighbor_subset:pc(X),difference_pool:pc(NB&~C[0])};
 const E=[[0,2],[0,3],[1,2],[1,3],[0,4],[4,5],[5,1],[2,6],[6,7],[7,3]];
 const g=process(8,graph(8,E));assert(g.rank===3,"sharp rank");for(const [u,v] of E.slice(0,4))assert(g.critical[u]&(1<<v),"sharp cross");
 stats.sharp_example={graph:"K4 with opposite edges subdivided twice",rank:g.rank,biclique_order:4,critical_cross_edges:4,total_critical_edges:g.critCount};
 return {...stats,passed:true};
};
console.log(JSON.stringify(audit(),null,2));
