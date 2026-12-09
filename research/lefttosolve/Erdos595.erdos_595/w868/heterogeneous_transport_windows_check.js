// Deterministic finite regression; not a Lean proof.
function regression(){
  let seed=0x868595;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296};
  const range=n=>Array.from({length:n},(_,i)=>i);
  const shuffle=a=>{a=a.slice();for(let i=a.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a};
  const key=(a,b)=>a+","+b;
  function graph(kind,n){
    let nv=kind==="torus"?n*n:3*n, e=new Map();
    function put(u,v,k){if(u===v)throw Error("loop");if(u>v){[u,v]=[v,u];k=-k}let id=key(u,v);if(e.has(id)&&e.get(id)!==k)throw Error("voltage disagreement");e.set(id,k)}
    if(kind==="torus"){for(let x=0;x<n;x++)for(let y=0;y<n;y++)for(let [dx,dy] of [[1,0],[0,1],[1,1]])put(x*n+y,((x+dx)%n)*n+(y+dy)%n,Math.floor((x+dx)/n))}
    else for(let u=0;u<nv;u++)for(let v=u+1;v<nv;v++)if(Math.floor(u/n)!==Math.floor(v/n))put(u,v,0);
    const triangles=[];for(let x=0;x<nv;x++)for(let y=x+1;y<nv;y++)if(e.has(key(x,y)))for(let z=y+1;z<nv;z++)if(e.has(key(x,z))&&e.has(key(y,z)))triangles.push([x,y,z]);
    return {nv,e,triangles};
  }
  function rank(cols,dim,p){
    const basis=new Map();let r=0;
    for(const c of cols){
      let a=Array(dim).fill(0);for(const [i,x] of c)a[i]=(a[i]+x+p)%p;
      for(let i=0;i<dim;i++){if(a[i]===0)continue;if(basis.has(i)){let b=basis.get(i),s=a[i];for(let j=i;j<dim;j++)a[j]=(a[j]-s*b[j]+p*p)%p}else{let z=1;while(a[i]*z%p!==1)z++;for(let j=i;j<dim;j++)a[j]=a[j]*z%p;basis.set(i,a);r++;break}}
    }return r;
  }
  const result={seed:"0x868595",cases:0,field_checks:0,flatness_checks:0,bound_checks:0,positive_weighted_bounds:0,strict_improvement_over_global_bound:0,strict_positive_improvement:0,failures:0,examples:[]};
  for(const [kind,n] of [["torus",4],["torus",5],["tripartite",3],["tripartite",4]]) {
    let {nv,e,triangles}=graph(kind,n);
    for(let d=2;d<=4;d++)for(let rep=0;rep<20;rep++){
      let g=range(nv).map(()=>shuffle(range(d)));
      function t(u,v,i){let k=u<v?e.get(key(u,v)):-e.get(key(v,u));return g[v][(g[u].indexOf(i)+k+d)%d]}
      for(const [x,y,z] of triangles)for(let i=0;i<d;i++){if(t(y,z,t(x,y,i))!==t(x,z,i))throw Error("not flat");result.flatness_checks++}
      let B=rep===0?triangles:triangles.filter(()=>rand()<0.7);if(!B.length)B=[triangles[0]];
      let common=rep%3===0?range(d).filter(()=>rand()<0.7):null;
      if(rep===0)common=range(d);
      let windows=new Map(), edges=new Map(), faceCols=[], chosen=0;
      for(const [x,y,z] of B){
        const F=common!==null?common:rep%3===1?shuffle(range(d)).slice(0,1+rep%d):range(d).filter(()=>rand()<0.5);
        for(const [u,v] of [[x,y],[x,z],[y,z]]){let k=key(u,v);edges.set(k,[u,v]);if(!windows.has(k))windows.set(k,new Set())}
        for(const i of F){let j=t(x,y,i);windows.get(key(x,y)).add(i);windows.get(key(x,z)).add(i);windows.get(key(y,z)).add(j);faceCols.push([[key(x,y),i,1],[key(x,z),i,-1],[key(y,z),j,1]]);chosen++}
      }
      let ix=new Map(), d1=[], count=0;
      for(const [k,[u,v]] of edges)for(const i of windows.get(k)){ix.set(k+";"+i,count++);d1.push([[u*d+i,-1],[v*d+t(u,v,i),1]])}
      let d2=faceCols.map(col=>col.map(([k,i,s])=>[ix.get(k+";"+i),s]));
      for(const col of d2){let v=Array(nv*d).fill(0);for(const [i,s] of col)for(const [j,a] of d1[i])v[j]+=s*a;if(v.some(x=>x!==0))throw Error("boundary composition")}
      let parent=range(nv), root=x=>{while(parent[x]!==x)x=parent[x];return x};
      let weight=0, forestEdges=0;
      for(const [k,[u,v]] of [...edges].sort((a,b)=>windows.get(b[0]).size-windows.get(a[0]).size)){let a=root(u),b=root(v);if(a!==b){parent[a]=b;weight+=windows.get(k).size;forestEdges++}}
      let bound=Math.max(0,chosen-count+weight);
      result.cases++;if(bound>0)result.positive_weighted_bounds++;
      if(common!==null){
        let Fp=new Set(common);for(const [x,y,z] of B)for(const i of common)Fp.add(t(x,y,i));
        let old=Math.max(0,chosen-(edges.size-forestEdges)*Fp.size);
        if(bound<old)throw Error("weaker than global bound");
        if(bound>old){result.strict_improvement_over_global_bound++;if(old===0)result.strict_positive_improvement++;if(result.examples.length<4)result.examples.push({kind,n,d,rep,faces:B.length,chosen,edges:edges.size,weighted_bound:bound,global_bound:old})}
      }
      for(const p of [2,3,5]){let r1=rank(d1,nv*d,p),r2=rank(d2,count,p),nullity=chosen-r2;result.field_checks++;if(r1<weight||r2>count-r1||nullity<bound)throw Error("rank bound failed");result.bound_checks++}
    }
  }
  return result;
}
console.log(JSON.stringify(regression(), null, 2));
