// W39 generation 55. Run with node verify-profiles.js.
function verify(){
  const assert=(x,m)=>{if(!x)throw Error(m||"assertion")}, sum=a=>a.reduce((s,x)=>s+x,0), product=a=>a.reduce((s,x)=>s*x,1), key=a=>a.join(","), sorted=a=>a.slice().sort((a,b)=>a-b), range=n=>Array.from({length:n},(_,i)=>i);
  function* cart(lists,i=0,a=[]){if(i===lists.length){yield a.slice();return}for(const x of lists[i]){a.push(x);yield*cart(lists,i+1,a);a.pop()}}
  function* alloc(n,b,a=[]){if(n===0){yield a.slice();return}for(let k=0;k<=b;k++){a.push(k);yield*alloc(n-1,b-k,a);a.pop()}}
  function unique(xs){return [...new Map(xs.map(x=>[key(x),x])).values()]}
  // Each support is oriented from its parent variable to its children.
  function profiles(d,u,E,b,T){
    const outgoing=d.map(()=>[]);E.forEach((e,i)=>outgoing[e[0]].push(i));
    function add(A,B){return unique([...cart([A,B])].map(([a,b])=>a.map((x,i)=>Math.min(T,x+b[i]))))}
    function at(v){
      let A=unique([...alloc(d[v],u[v])].map(a=>a.map(x=>Math.min(T,x))));
      for(const i of outgoing[v]){
        const ch=E[i].slice(1), cp=ch.map(at), gs=[];
        for(const ps of cart(cp)){
          const costs=[...cart(ps)].map(sum);
          const base=Math.min(T,Math.min(...costs));
          const phi=range(T+1).map(t=>sum(costs.map(c=>Math.max(0,t-c))));
          function* g(n,rem,a=[]){if(!n){yield a.slice();return}for(let t=base;t<=T;t++)if(phi[t]<=rem){a.push(t);yield*g(n-1,rem-phi[t],a);a.pop()}}
          gs.push(...g(d[v],b[i]));
        }
        A=add(A,unique(gs));
      }
      return unique(A.map(sorted));
    }
    return at(0);
  }
  // Independent direct enumeration of complete multiset placements, not the message recursion.
  function regression(d,E,max,T){
    const supports=d.map((_,i)=>[i]).concat(E), sizes=supports.map(e=>product(e.map(i=>d[i])));
    const choices=sizes.map((n,i)=>[...alloc(n,max[i])]);
    const assignments=[...cart(d.map(range))];
    const idx=assignments.map(x=>supports.map(e=>e.reduce((a,v)=>a*d[v]+x[v],0)));
    const table=new Map();let placements=0;
    for(const a of cart(choices)){
      const budget=key(a.map(sum)),r=Array(d[0]).fill(T);
      for(let i=0;i<assignments.length;i++){
        const hit=sum(idx[i].map((j,k)=>a[k][j]));
        r[assignments[i][0]]=Math.min(r[assignments[i][0]],hit);
      }
      if(!table.has(budget))table.set(budget,new Set());
      table.get(budget).add(key(sorted(r)));placements++;
    }
    const budgets=[...cart(max.map(x=>range(x+1)))].sort((a,b)=>sum(a)-sum(b));let profileChecks=0;
    for(const a of budgets){
      const k=key(a),s=table.get(k)||new Set();
      for(let i=0;i<a.length;i++)if(a[i]){const p=a.slice();p[i]--;for(const x of table.get(key(p)))s.add(x)}
      table.set(k,s);
      const q=new Set(profiles(d,a.slice(0,d.length),E,a.slice(d.length),T).map(key));
      assert(q.size===s.size&&[...q].every(x=>s.has(x)),"direct placement discrepancy "+k);
      profileChecks+=q.size;
    }
    return {placements,budget_vectors:budgets.length,profile_memberships:profileChecks};
  }
  const pair=regression([2,2],[[0,1]],[3,3,4],3),
    star=regression([2,2,2],[[0,1],[0,2]],[2,2,2,2,2],3),
    hyper=regression([2,2,2],[[0,1,2]],[2,2,2,2],3),
    path=regression([2,2,2,2],[[0,1],[1,2],[2,3]],[1,1,1,1,1,1,1],3);
  const abs=profiles([4,6],[0,4],[[0,1]],[16],3);
  assert(Math.max(...abs.map(x=>x[0]))===1);
  const oldPair=Math.min(...range(3).map(t=>t+Math.floor(16/(4*(6-Math.floor(4/(t+1)))))));assert(oldPair===2);
  const p24=profiles([4,6,12],[3,4,5],[[0,1],[0,2]],[6,6],3);
  const robust=Math.min(...p24.map(x=>x.filter(y=>y<=2).length));assert(robust===3);
  assert(p24.some(x=>key(x)==="0,0,0,3"));
  const oldA=3+Math.min(...range(3).map(t=>4*t+Math.floor(6/(6-Math.floor(4/(t+1))))))+Math.min(...range(3).map(t=>4*t+Math.floor(6/(12-Math.floor(5/(t+1))))));
  assert(oldA===6);const oldRoot=4-Math.floor(oldA/3);assert(oldRoot===2);
  let fixedBest=0,fixedCases=0;for(const [a,b,c,d,e] of alloc(5,2)){const k7=6-Math.floor(4/(b+1)),k13=12-Math.floor(5/(c+1));fixedBest=Math.max(fixedBest,4-Math.floor(3/(a+1))-Math.floor(6/((d+1)*k7))-Math.floor(6/((e+1)*k13)));fixedCases++}
  assert(fixedBest===2&&fixedCases===21);
  // Subwheel of g54, dropping one hub unary and one 5--13 atom.
  const rows=[
    [5,20,[5],[1]],[11,10,[5],[1]],[31,30,[5],[1]],
    [13,28,[7],[1]],[29,14,[7],[2]],[211,42,[7],[3]],[421,84,[7],[4]],
    [79,78,[13],[1]],[233,52,[13],[2]],[521,26,[13],[3]],[859,78,[13],[4]],[135721,156,[13],[5]],
    ...[[71,70],[911,70],[141961,140],[21211,210],[767131,210],[8288823481,420]].map(([p,P])=>[p,P,[5,7],[1,1]]),
    ...[[131,130],[1951,390],[2081,130],[2731,390],[24571,130],[866581,390]].map(([p,P])=>[p,P,[5,13],[1,1]])];
  const coords=[5,7,13],L=12*product(coords), grid=[...cart(coords.map(q=>range(q-1).map(x=>x+1)))];
  const rep=x=>{for(let u=1;u<L;u+=12)if(coords.every((q,j)=>u%q===x[j]))return u;throw Error("CRT")};
  function fib(n,p){if(!n)return [0n,1n];const [a,b]=fib(Math.floor(n/2),p),c=(a*((2n*b-a+p)%p))%p,d=(a*a+b*b)%p;return n%2?[d,(c+d)%p]:[c,d]}
  const tables=rows.map(([p,P,S])=>{
    for(let d=2;d*d<=p;d++)assert(p%d!==0,"nonprime");
    let a=0,b=1;const t=[];do{t.push(a);[a,b]=[b,(a+b)%p]}while(a!==0||b!==1);
    assert(t.length===P&&L%P===0&&key(coords.filter(q=>P%q===0))===key(S));
    assert(fib(P,BigInt(p)).join(",")==="0,1");
    return t;
  });
  const parity={};let checks=0;
  for(const m of [2,6]){
    const residues=rows.map(([p,P,S,t],i)=>tables[i][m*rep(coords.map(q=>S.includes(q)?t[S.indexOf(q)]:1))%P]);
    const maps=rows.map(()=>new Map()), minima=Array(4).fill(99), hist={};
    for(const x of grid){const u=rep(x);let count=0;
      rows.forEach(([p,P,S,t],i)=>{const cell=key(S.map(q=>x[coords.indexOf(q)])),val=tables[i][m*u%P];assert(BigInt(val)===fib(m*u,BigInt(p))[0]&&val!==0);if(maps[i].has(cell))assert(maps[i].get(cell)===val);maps[i].set(cell,val);assert((val===residues[i])===(cell===key(t)));count+=val===residues[i]?1:0;checks++});
      minima[x[0]-1]=Math.min(minima[x[0]-1],count);hist[count]=(hist[count]||0)+1;
    }
    maps.forEach((f,i)=>{assert(f.size===product(rows[i][2].map(q=>q-1))&&new Set(f.values()).size===f.size)});
    assert(key(minima)==="3,0,0,0");
    parity[m]={residues,root_minima:minima,histogram:hist};
  }
  return {abstract_regressions:{pair,star,hyper,path},strict_abstract_example:{old_min_upper:oldPair,new_exact_worst_min:1,attainable_profiles:abs.length},fibonacci_wheel:{primes:rows.length,assignments_per_parity:grid.length,old_mean_root_capacity:oldRoot,old_fixed_cap_root_capacity:fixedBest,fixed_cap_allocations:fixedCases,new_exact_robust_root_capacity:robust,attainable_truncated_root_profiles:p24.length,profiles:p24.map(key).sort(),predicate_checks:checks,parity}};
}
console.log(JSON.stringify(verify(),null,2));
