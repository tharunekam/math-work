// W39 generation 57. Derived from generation 56 verify-balanced.js (cb1e5f44d7fe6f213ca038021ffb3f6eb8181175); exact cell multiplicity caps. Run: node verify-capped.js
function verify(){
  const assert=(x,m)=>{if(!x)throw Error(m||"assertion")},sum=a=>a.reduce((s,x)=>s+x,0),key=a=>a.join(","),range=n=>Array.from({length:n},(_,i)=>i),prod=a=>a.reduce((s,x)=>s*x,1),min=(a,b)=>a<b?a:b;
  function* cart(lists,i=0,a=[]){if(i===lists.length){yield a.slice();return}for(const x of lists[i]){a.push(x);yield*cart(lists,i+1,a);a.pop()}}
  function* alloc(n,b,h,a=[]){if(n===0){yield a.slice();return}for(let k=0;k<=Math.min(b,h);k++){a.push(k);yield*alloc(n-1,b-k,h,a);a.pop()}}
  function total(d0,u0,E,b0,T,uc0,ec0){
    const d=d0.map(BigInt),u=u0.map(BigInt),b=b0.map(BigInt),uc=uc0.map(BigInt),ec=ec0.map(BigInt),out=d.map(()=>[]);
    E.forEach((e,i)=>out[e[0]].push(i));
    function at(v){
      const D=d[v],cap=D*BigInt(T);let M=min(u[v],D*min(BigInt(T),uc[v]));
      for(const i of out[v]){
        let H=Array(T+1).fill(0n);H[0]=1n;let low=0n;
        for(const w of E[i].slice(1)){
          const s=at(w),q=Number(s/d[w]),r=s%d[w],N=Array(T+1).fill(0n);low+=BigInt(q);
          for(let z=0;z<=T;z++){N[Math.min(T,z+q)]+=H[z]*(d[w]-r);if(r)N[Math.min(T,z+q+1)]+=H[z]*r}H=N;
        }
        const phi=[0n];let count=0n;
        for(let t=0;t<T;t++){count+=H[t];phi.push(phi[t]+count)}
        const Q=Number(min(BigInt(T),ec[i]+low));
        let q=Q;while(D*phi[q]>b[i])q--;
        let g=D*BigInt(q);if(q<Q)g+=min(D-1n,(b[i]-D*phi[q])/(phi[q+1]-phi[q]));M+=g;
      }
      return min(M,cap);
    }
    return at(0);
  }
  function capacity(d,u,E,b,T,uc,ec){
    let lo=0n,hi=BigInt(d[0])+1n;
    while(hi-lo>1n){const k=(lo+hi)/2n;if(total([k,...d.slice(1)],u,E,b,T,uc,ec)===k*BigInt(T))lo=k;else hi=k}
    return BigInt(d[0])-lo;
  }
  function regression(d,E,max,T,caps){
    const supports=d.map((_,i)=>[i]).concat(E),sizes=supports.map(e=>prod(e.map(i=>d[i])));
    const choices=sizes.map((n,i)=>[...alloc(n,max[i],caps[i])]),assignments=[...cart(d.map(range))];
    const idx=assignments.map(x=>supports.map(e=>e.reduce((a,v)=>a*d[v]+x[v],0))),table=new Map();let placements=0;
    for(const a of cart(choices)){
      const B=key(a.map(sum)),r=Array(d[0]).fill(T);
      for(let i=0;i<assignments.length;i++){const hit=sum(idx[i].map((j,k)=>a[k][j]));r[assignments[i][0]]=Math.min(r[assignments[i][0]],hit)}
      if(!table.has(B))table.set(B,{sum:-1,good:d[0],profiles:new Set()});
      const z=table.get(B);z.sum=Math.max(z.sum,sum(r));z.good=Math.min(z.good,r.filter(x=>x<T).length);z.profiles.add(key(r.slice().sort((a,b)=>a-b)));placements++;
    }
    const budgets=[...cart(max.map(x=>range(x+1)))].sort((a,b)=>sum(a)-sum(b));let checks=0;
    for(const a of budgets){
      if(!table.has(key(a)))table.set(key(a),{sum:-1,good:d[0],profiles:new Set()});
      const z=table.get(key(a));
      for(let i=0;i<a.length;i++)if(a[i]){const prev=a.slice();prev[i]--;const p=table.get(key(prev));z.sum=Math.max(z.sum,p.sum);z.good=Math.min(z.good,p.good);for(const x of p.profiles)z.profiles.add(x)}
      const u=a.slice(0,d.length),b=a.slice(d.length),uc=caps.slice(0,d.length),ec=caps.slice(d.length);
      const M=Number(total(d,u,E,b,T,uc,ec)),C=Number(capacity(d,u,E,b,T,uc,ec)),q=Math.floor(M/d[0]),r=M%d[0];
      assert(M===z.sum&&C===z.good&&z.profiles.has(key([...Array(d[0]-r).fill(q),...Array(r).fill(q+1)])),"direct placement disagreement "+key(a));checks++;
    }
    return {d,E,max,T,caps,placements,budget_vectors:checks};
  }
  const tests=[
    regression([2,2],[[0,1]],[3,3,4],3,[1,2,1]),
    regression([2,2,2],[[0,1],[0,2]],[2,2,2,3,3],3,[2,1,1,1,2]),
    regression([2,2,2],[[0,1,2]],[2,2,2,3],3,[1,2,1,1]),
    regression([2,2,2,2],[[0,1],[1,2],[2,3]],[2,1,1,1,2,2,2],3,[1,1,1,1,1,1,1]),
    regression([3,2,2],[[0,1,2]],[3,2,2,3],4,[1,1,2,1]),
    regression([2,2,2,2],[[0,1,2],[2,3]],[1,1,1,1,2,2],2,[1,0,1,1,1,0]),
    regression([1,2],[[0,1]],[3,3,4],4,[0,2,0])
  ];
  const coords=[7,5,13,11],d=coords.map(q=>q-1),u=[4,3,5,4],E=[[0,1],[1,2],[1,3]],b=[6,6,7],T=3;
  const uc=[1,3,3,3],ec=[3,3,3],unrestricted=[3,3,3,3];
  const totals=range(6).map(i=>Number(total([i+1,...d.slice(1)],u,E,b,T,uc,ec))),cap=Number(capacity(d,u,E,b,T,uc,ec));
  const oldTotals=range(6).map(i=>Number(total([i+1,...d.slice(1)],u,E,b,T,unrestricted,ec))),oldCap=Number(capacity(d,u,E,b,T,unrestricted,ec));
  assert(key(totals)==="3,5,7,9,10,11"&&cap===5&&key(oldTotals)==="3,6,8,9,10,11"&&oldCap===4);
  const rows=[
    [5,20,[5],[1]],[11,10,[5],[2]],[31,30,[5],[3]],
    [13,28,[7],[1]],[29,14,[7],[2]],[211,42,[7],[3]],[421,84,[7],[4]],
    ...[[79,78],[233,52],[521,26],[859,78],[135721,156]].map(([p,P])=>[p,P,[13],null]),
    ...[[71,70],[911,70],[141961,140],[21211,210],[767131,210],[8288823481,420]].map(([p,P],i)=>[p,P,[5,7],i<4?[i+1,1]:null]),
    ...[[131,130],[1951,390],[2081,130],[2731,390],[24571,130],[866581,390]].map(([p,P])=>[p,P,[5,13],null]),
    ...[[89,44],[199,22],[19801,132],[9901,66]].map(([p,P],i)=>[p,P,[11],[i+1]]),
    ...[[661,220],[474541,220],[331,110],[39161,110],[86461,660],[900241,660],[518101,660]].map(([p,P],i)=>[p,P,[5,11],i<6?[4,i+5]:null])
  ];
  assert(rows.length===35&&new Set(rows.map(x=>x[0])).size===35);
  const L=12*prod(coords),grid=[...cart(coords.map(q=>range(q-1).map(x=>x+1)))],reps=new Map();
  for(let j=1;j<L;j+=12)if(coords.every(q=>j%q!==0))reps.set(key(coords.map(q=>j%q)),j);
  assert(reps.size===grid.length);
  function fib(n,p){if(!n)return [0n,1n];const [a,b]=fib(Math.floor(n/2),p),c=(a*((2n*b-a+p)%p))%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
  const tables=rows.map(([p,P,S])=>{
    for(let v=2;v*v<=p;v++)assert(p%v!==0,"prime");
    let a=0,b=1;const t=[];do{t.push(a);[a,b]=[b,(a+b)%p]}while(a!==0||b!==1);
    assert(t.length===P&&L%P===0&&key(coords.filter(q=>P%q===0).sort((a,b)=>a-b))===key(S.slice().sort((a,b)=>a-b)));
    assert(fib(P,BigInt(p)).join(",")==="0,1");for(let v=1;v<P;v++)if(P%v===0)assert(fib(v,BigInt(p)).join(",")!=="0,1");return t;
  });
  let checks=0;const parity={};
  for(const m of [2,6]){
    const residues=rows.map(([p,P,S,t],i)=>t?tables[i][m*reps.get(key(coords.map(q=>S.includes(q)?t[S.indexOf(q)]:1)))%P]:0);
    const maps=rows.map(()=>new Map()),mins=Array(6).fill(99),hist={};let maxRootUnary=0;
    for(const x of grid){let c=0,unary=0;const j=reps.get(key(x));rows.forEach(([p,P,S,t],i)=>{
      const cell=key(S.map(q=>x[coords.indexOf(q)])),v=tables[i][m*j%P];
      assert(BigInt(v)===fib(m*j,BigInt(p))[0]&&v!==0);if(maps[i].has(cell))assert(maps[i].get(cell)===v);
      maps[i].set(cell,v);assert((v===residues[i])===(t!==null&&cell===key(t)));c+=v===residues[i];
      if(S.length===1&&S[0]===7)unary+=v===residues[i];checks++;
    });maxRootUnary=Math.max(maxRootUnary,unary);mins[x[0]-1]=Math.min(mins[x[0]-1],c);hist[c]=(hist[c]||0)+1}
    maps.forEach((f,i)=>assert(f.size===prod(rows[i][2].map(q=>q-1))&&new Set(f.values()).size===f.size));
    assert(key(mins)==="3,2,2,2,1,1"&&maxRootUnary===1);parity[m]={residues,root_minima:mins,histogram:hist,max_root_unary:maxRootUnary};
  }
  return {abstract_regressions:tests,placements:sum(tests.map(x=>x.placements)),budget_vectors:sum(tests.map(x=>x.budget_vectors)),wheel:{primes:rows.length,coordinates:coords,domain_sizes:d,unary_budgets:u,edge_budgets:b,unary_caps:uc,edge_caps:ec,cap_threshold:T,old_totals:oldTotals,new_totals:totals,old_capacity:oldCap,new_capacity:cap,assignments_per_parity:grid.length,predicate_checks:checks,parity}};
}
console.log(JSON.stringify(verify(),null,2));
