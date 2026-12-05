// Exhaustive labelled triangle-free graphs through five vertices. No asymptotic inference.
function audit(maxN=5) {
 const M=[0,2,5,8,13,17,22];
 const counts={maxN,graphs:0,punctures:0,grafts:0,independentPunctures:0,formulaChecks:0,oversizedChecks:0,feasibleChecks:0,fullLocalChecks:0,hallChecks:0,nontrivialLocalizedFullChecks:0};
 const pc=x=>{let c=0;while(x){x&=x-1;c++}return c};
 const bit=x=>31-Math.clz32(x&-x);
 function run(n,adj){
  counts.graphs++;
  const all=(1<<n)-1,ind=new Uint8Array(1<<n),rank=new Uint8Array(1<<n);ind[0]=1;
  // Explicit enumeration of old independent sets and all masks containing them.
  for(let m=1;m<=all;m++){const v=bit(m),r=m^(1<<v);ind[m]=ind[r]&&!(adj[v]&r)}
  for(let m=0;m<=all;m++){let best=0;for(let s=m;;s=(s-1)&m){if(ind[s])best=Math.max(best,pc(s));if(!s)break}rank[m]=best}
  const a=rank[all],max=M[a],extreme=n===max;
  for(let Z=0;Z<=all;Z++){
   counts.punctures++;if(ind[Z])counts.independentPunctures++;
   const W=all^Z,labels=[];
   for(let p=W;;p=(p-1)&W){if(ind[p])labels.push(p);if(!p)break}
   const inc=p=>{let c=0;for(let t=Z;t;t&=t-1){const v=bit(t);if(adj[v]&p)c|=1<<v}return c};
   function check(P){
    const q=P.length, subsets=1<<q,unions=new Int32Array(subsets), sizes=new Uint8Array(subsets);
    let left=rank[W], feasible=true;
    for(let s=1;s<subsets;s++){let i=bit(s),r=s^(1<<i);unions[s]=unions[r]|P[i];sizes[s]=sizes[r]+1;let val=sizes[s]+rank[W&~unions[s]];left=Math.max(left,val);if(val>a)feasible=false}
    const C=inc(unions[subsets-1]),reserve=Z&~C;
    for(let T=reserve;;T=(T-1)&reserve){
     if(ind[T]){
      counts.grafts++;
      // Independent actual graph computation, using deletion recurrence on
      // the full retained graph plus new vertices and real join edges.
      const A=adj.slice();
      for(let i=0;i<q;i++){A.push(P[i]|T);for(let m=P[i]|T;m;m&=m-1)A[bit(m)]|=1<<(n+i)}
      const mask=W|T|(((1<<q)-1)<<n), memo=new Map([[0,0]]);
      function actual(m){if(memo.has(m))return memo.get(m);let v=bit(m),r=m^(1<<v);let ans=Math.max(actual(r),1+actual(r&~A[v]));memo.set(m,ans);return ans}
      let right=rank[W];
      for(let B=T;;B=(B-1)&T){let U=0;for(let b=B;b;b&=b-1)U|=adj[bit(b)]&W;right=Math.max(right,pc(B)+rank[W&~U]);if(!B)break}
      let real=actual(mask),pred=Math.max(left,right);
      if(real!==pred||right>a)throw Error("rank formula");
      counts.formulaChecks++;
      const r=max-pc(W)-pc(T);
      if(q>r){counts.oversizedChecks++;if(real<=a||left<=a||feasible)throw Error("oversized left witness")}
      if(feasible){counts.feasibleChecks++;if(q>r)throw Error("reserve bound")}
      if(q===r+1&&r<=a&&P.every(p=>a-rank[W&~p]>=r)){
       counts.fullLocalChecks++;
       if(rank[W&~unions[subsets-1]]!==a-r)throw Error("full local rank");
       if(r>=1&&pc(Z)>r&&P.some(p=>p!==P[0]))counts.nontrivialLocalizedFullChecks++;
      }
     }
     if(!T)break;
    }
    if(extreme&&feasible){
     for(let s=1;s<subsets;s++){
      counts.hallChecks++;
      const c=inc(unions[s]);if(sizes[s]+rank[Z&~c]>pc(Z))throw Error("incidence inequality");
      if(ind[Z]&&sizes[s]>pc(c))throw Error("Hall");
     }
    }
   }
   function choose(P,lo){if(P.length)check(P);if(P.length===3)return;for(let i=lo;i<labels.length;i++)choose(P.concat(labels[i]),i)}
   choose([],0)
  }
 }
 for(let n=0;n<=maxN;n++){
  const edges=[];for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)edges.push([u,v]);
  for(let m=0;m<(1<<edges.length);m++){
   const A=Array(n).fill(0);let ok=true;
   for(let i=0;i<edges.length;i++)if(m&(1<<i)){let [u,v]=edges[i];if(A[u]&A[v]){ok=false;break}A[u]|=1<<v;A[v]|=1<<u}
   if(ok)run(n,A)
  }
 }
 return {...counts,passed:true}
}
console.log(JSON.stringify(audit(5),null,2));
