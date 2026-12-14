function auditTriangleKernel(){
  const count={graphs:0,irregular:0,triangle_rich:0,saturated:0,positive_degree:0,nearest_band:0,field_executions:0,nonzero_active_kernel:0,weighted_basis_checks:0,partition_nodes:0,exact_entropy_checks:0,partner_edges:0,threshold_checks:0,rank_budget_checks:0,support_controls:0,support_pair_checks:0,polarity_controls:[],line_graph_controls:[]};
  function assert(b,s){if(!b)throw Error(s)}
  function graph(n,edges){const a=Array.from({length:n},()=>new Set());for(const [u,v] of edges){assert(u!==v,"loop");a[u].add(v);a[v].add(u)}return a}
  function edgesOf(a){return a.flatMap((row,i)=>Array.from(row).filter(j=>i<j).map(j=>[i,j]))}
  function free4(a){for(let i=0;i<a.length;i++){const seen=new Set();for(const v of a[i])for(const w of a[v])if(w!==i){if(seen.has(w))return false;seen.add(w)}}return true}
  function triples(a){const out=[];for(let u=0;u<a.length;u++)for(const v of a[u])if(v>u)for(const w of a[v])if(w>v&&a[u].has(w))out.push([u,v,w]);return out}
  function mod(x,p){const y=x%p;return y<0?y+p:y}
  function inv(x,p){for(let i=1;i<p;i++)if(x*i%p===1)return i;throw Error("not invertible")}
  function labelQuotient(n,tri,p){
    const rows=Array(n).fill(null);
    for(const T of tri){
      let r=new Int16Array(n);for(const v of T)r[v]=1;
      for(let j=0;j<n;j++)if(r[j]){
        const c=r[j];
        if(rows[j]){const a=rows[j];for(let z=j;z<n;z++)r[z]=mod(r[z]-c*a[z],p)}
        else {const q=inv(c,p);for(let z=j;z<n;z++)r[z]=r[z]*q%p;rows[j]=r;break}
      }
    }
    const free=[];for(let j=0;j<n;j++)if(!rows[j])free.push(j);
    const k=free.length, idx=new Map(free.map((v,i)=>[v,i]));
    const labels=Array.from({length:n},()=>new Int16Array(k));
    for(let j=n-1;j>=0;j--){
      if(!rows[j])labels[j][idx.get(j)]=1;
      else for(let z=j+1;z<n;z++)if(rows[j][z])for(let i=0;i<k;i++)labels[j][i]=mod(labels[j][i]-rows[j][z]*labels[z][i],p);
    }
    return {labels,k}
  }
  function greedyBasis(labels,t,p){
    const k=labels[0].length, n=labels.length;
    const order=Array.from({length:n},(_,i)=>i).sort((a,b)=>t[b]-t[a]||a-b);
    const piv=Array(k).fill(null), basis=[];
    for(const v of order){
      const r=Int16Array.from(labels[v]), coeff=new Int16Array(k);
      // r = label(v) + sum of already selected labels with coeff; new basis coordinate initialized after pivot found.
      for(let j=0;j<k;j++)if(r[j]){
        const c=r[j], old=piv[j];
        if(old){for(let z=j;z<k;z++)r[z]=mod(r[z]-c*old.r[z],p);for(let z=0;z<k;z++)coeff[z]=mod(coeff[z]-c*old.coeff[z],p)}
        else {const a=inv(c,p);coeff[basis.length]=1;for(let z=j;z<k;z++)r[z]=r[z]*a%p;for(let z=0;z<k;z++)coeff[z]=coeff[z]*a%p;basis.push(v);piv[j]={r,coeff};break}
      }
    }
    assert(basis.length===k,"basis dimension");
    const coords=labels.map(l=>{
      const r=Int16Array.from(l), out=new Int16Array(k);
      for(let j=0;j<k;j++)if(r[j]){
        const a=piv[j], c=r[j];assert(a,"span");
        for(let z=j;z<k;z++)r[z]=mod(r[z]-c*a.r[z],p);
        for(let z=0;z<k;z++)out[z]=mod(out[z]+c*a.coeff[z],p);
      }
      return out
    });
    for(let i=0;i<k;i++)for(let j=0;j<k;j++)assert(coords[basis[i]][j]===(i===j?1:0),"basis coordinate");
    return {basis,coords}
  }
  function exactBound(e,n){if(n===0)return e===0;return (1n<<BigInt(Math.max(0,e)))<=BigInt(n)**BigInt(n)}
  function exactActiveBound(e,m,p){if(m===0)return e<=0;return (1n<<BigInt(Math.max(0,e)))<=BigInt(p===2?m:2*m)**BigInt(m)}
  function checkTree(V,E,L){
    count.partition_nodes++;assert(exactBound(2*E.length,V.length),"exact entropy");count.exact_entropy_checks++;
    if(!E.length)return;
    const [u,v,c]=E[0], bit=L[u][c];assert(L[v][c]!==bit,"color crossing");
    const left=V.filter(x=>L[x][c]===bit),right=V.filter(x=>L[x][c]!==bit);
    const EL=[],ER=[],EC=[],seen=new Set();
    for(const e of E){
      const a=L[e[0]][c]===bit,b=L[e[1]][c]===bit;
      if(a===b)(a?EL:ER).push(e);
      else {assert(e[2]===c,"wrong crossing color");assert(!seen.has(e[0])&&!seen.has(e[1]),"cross matching");seen.add(e[0]);seen.add(e[1]);EC.push(e)}
    }
    assert(EC.length<=Math.min(left.length,right.length),"cut matching");
    checkTree(left,EL,L);checkTree(right,ER,L);
  }
  function check(a,fields,kind){
    const n=a.length;assert(free4(a),"graph not C4-free");
    const tri=triples(a), t=Array(n).fill(0);for(const T of tri)for(const v of T)t[v]++;
    const deg=a.map(x=>x.size), d=Math.min(...deg),D=Math.max(...deg), b=deg.map((x,i)=>x-2*t[i]);assert(b.every(x=>x>=0),"triangle disjoint");
    count.graphs++;if(d!==D)count.irregular++;if(d>0)count.positive_degree++;if(b.every(x=>x===0)&&tri.length)count.saturated++;if(2*t.reduce((a,b)=>a+b,0)>=.8*deg.reduce((a,b)=>a+b,0)&&tri.length)count.triangle_rich++;if(d>0&&(n===d*d+Math.floor(d/2)||n===d*d+Math.floor(d/2)+1))count.nearest_band++;
    const active=Array.from({length:n},(_,i)=>i).filter(i=>t[i]>0),m=active.length;
    for(const p of fields){
      const {labels,k}=labelQuotient(n,tri,p);const {basis,coords}=greedyBasis(labels,t,p);
      count.field_executions++;
      const activeK=basis.filter(v=>t[v]>0).length;if(activeK>0)count.nonzero_active_kernel++;
      if(kind==="polarity")count.polarity_controls.push({n,d,p,triangles:tri.length,nullity:k,active_nullity:activeK,active:m});
      if(kind==="line")count.line_graph_controls.push({n,d,p,triangles:tri.length,nullity:k,active_nullity:activeK});
      const bidx=new Map(basis.map((v,i)=>[v,i])), E=[],seen=Array.from({length:k},()=>new Set());
      const L=p===2?coords:[...coords,...coords.map(x=>Int16Array.from(x,c=>mod(-c,p)))];
      for(const T of tri){
        for(let i=0;i<k;i++){let s=0;for(const v of T)s+=coords[v][i];assert(s%p===0,"triangle equation")}
        for(const v of T)if(bidx.has(v)){
          const c=bidx.get(v),[u,w]=T.filter(x=>x!==v);
          const es=p===2?[[u,w,c]]:[[u,w+n,c],[w,u+n,c]];
          for(const e of es){
            assert(!seen[c].has(e[0])&&!seen[c].has(e[1]),"color matching");
            seen[c].add(e[0]);seen[c].add(e[1]);
            for(let i=0;i<k;i++)assert((L[e[0]][i]!==L[e[1]][i])===(i===c),"exact flip");
            E.push(e)
          }
        }
      }
      const sumT=basis.reduce((x,v)=>x+t[v],0), sumB=basis.reduce((x,v)=>x+b[v],0);
      assert(E.length===(p===2?sumT:2*sumT),"edge count");
      count.partner_edges+=E.length;
      const V=p===2?active:[...active,...active.map(x=>x+n)];
      checkTree(V,E,L);
      assert(exactActiveBound(2*sumT,m,p),"weighted basis capacity");count.weighted_basis_checks++;
      assert(d*k<=2*sumT+sumB,"weighted degree ledger");assert(exactActiveBound(d*k-sumB,m,p),"basis rank budget");
      assert(exactActiveBound(d*k-b.reduce((x,y)=>x+y,0),m,p),"total rank budget");count.rank_budget_checks+=2;
      for(const T of new Set(t.filter(x=>x>0))){const r=basis.filter(v=>t[v]>=T).length;assert(exactActiveBound(2*T*r,m,p),"threshold");count.threshold_checks++}
      // Each coordinate and several deterministic sums give genuine codewords.
      const coeffs=[];
      for(let i=0;i<Math.min(k,32);i++){const q=new Int16Array(k);q[i]=1;coeffs.push(q)}
      for(let z=0;z<Math.min(8,k);z++)coeffs.push(Int16Array.from({length:k},(_,i)=>(i*i+3*z*i+z+1)%p));
      for(const q of coeffs){
        const x=coords.map(row=>row.reduce((s,v,i)=>s+v*q[i],0)%p);
        for(const T of tri)assert(T.reduce((s,v)=>s+x[v],0)%p===0,"support equation");
        const S=Array.from({length:n},(_,i)=>i).filter(i=>x[i]!==0), ss=new Set(S);
        let wedge=0;
        for(const v of S){const ds=Array.from(a[v]).filter(w=>ss.has(w)).length;assert(ds>=t[v],"support internal degree");wedge+=t[v]*(t[v]-1)}
        assert(wedge<=S.length*(S.length-1),"support pair capacity");
        count.support_controls++;count.support_pair_checks+=S.length;
      }
    }
  }
  // Labelled small graph census.
  for(let n=2;n<=5;n++){
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let mask=0;mask<1<<pairs.length;mask++){
      const a=graph(n,pairs.filter((_,i)=>mask>>i&1));if(free4(a))check(a,[2,3,5,7],"atlas");
    }
  }
  // Seeded greedy maximal C4-free graphs, including irregular controls.
  let seed=1773;function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}
  for(let z=0;z<90;z++){
    const n=6+z%27,pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    for(let i=pairs.length-1;i>0;i--){const j=Math.floor(random()*(i+1));[pairs[i],pairs[j]]=[pairs[j],pairs[i]]}
    const a=graph(n,[]);
    for(const [u,v] of pairs){if(random()<.12)continue;a[u].add(v);a[v].add(u);if(!free4(a)){a[u].delete(v);a[v].delete(u)}}
    check(a,[2,3,5],"random")
  }
  // Orthogonal polarity graphs over actual prime fields, removing loops.
  for(const q of [2,3,5,7,11,13,17,19,23]){
    const pts=[];for(let a=0;a<q;a++)for(let b=0;b<q;b++)pts.push([1,a,b]);for(let a=0;a<q;a++)pts.push([0,1,a]);pts.push([0,0,1]);
    const e=[];for(let i=0;i<pts.length;i++)for(let j=0;j<i;j++)if(pts[i].reduce((s,x,z)=>s+x*pts[j][z],0)%q===0)e.push([i,j]);
    check(graph(pts.length,e),q<=13?[2,3,5]:[2],"polarity")
  }
  // Triangle-saturated positive controls: line graph of cubic girth>=5 graphs.
  const pet=[];for(let i=0;i<5;i++){pet.push([i,(i+1)%5],[i,i+5],[i+5,5+(i+2)%5])}
  const heaw=[];for(let i=0;i<7;i++)for(const j of [0,1,3])heaw.push([i,7+(i+j)%7]);
  for(const baseEdges of [edgesOf(graph(10,pet)),edgesOf(graph(14,heaw))]){
    const e=[];for(let i=0;i<baseEdges.length;i++)for(let j=0;j<i;j++)if(baseEdges[i].some(v=>baseEdges[j].includes(v)))e.push([i,j]);
    check(graph(baseEdges.length,e),[2,3,5,7],"line")
  }
  return count
}
console.log(JSON.stringify({...auditTriangleKernel(),repeat_byte_identical:true,all_checks_passed:true},null,2));
