// Exact finite regression for GreedyLayerMatching.md. Node.js, no packages.
// First algorithm: rank deletion DP and augmenting paths.
// Second algorithm: explicit independent subsets, backtracking matchings,
// and independent component traversal. Both audit each greedy prefix of
// length 3..6, including empty residual layers.
function audit(mode, maxN=6) {
  const counts={graphs:0,greedyTriples:0,greedyPrefixes:0,pairChecks:0,cycleCoverChecks:0,
    slotOverlapChecks:0,noncollisionChecks:0,shortPathChecks:0};
  const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
  for(let n=0;n<=maxN;n++){
    const pairs=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
    const full=(1<<n)-1;
    const bits=m=>Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1);
    const pop=m=>bits(m).length;
    for(let mask=0;mask<(1<<pairs.length);mask++){
      const adj=Array(n).fill(0);
      for(let k=0;k<pairs.length;k++)if((mask>>k)&1){let [i,j]=pairs[k];adj[i]|=1<<j;adj[j]|=1<<i}
      let tf=true;
      for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)if((adj[i]>>j)&1)if(adj[i]&adj[j])tf=false;
      if(!tf)continue;
      counts.graphs++;
      const alpha=new Int8Array(full+1),ind=new Uint8Array(full+1);ind[0]=1;
      if(mode===0){
        for(let m=1;m<=full;m++){
          const v=bits(m)[0],rest=m^(1<<v);
          ind[m]=ind[rest]&&!(adj[v]&rest);
          alpha[m]=Math.max(alpha[rest],1+alpha[rest&~adj[v]]);
        }
      }else{
        for(let m=1;m<=full;m++)ind[m]=bits(m).every(v=>!(adj[v]&m));
        for(let m=0;m<=full;m++)for(let x=m;;x=(x-1)&m){
          if(ind[x])alpha[m]=Math.max(alpha[m],pop(x));
          if(!x)break;
        }
      }
      const maxima=m=>{
        const out=[];
        if(mode===0){for(let x=m;;x=(x-1)&m){if(ind[x]&&pop(x)===alpha[m])out.push(x);if(!x)break}}
        else for(let x=0;x<=full;x++)if((x&m)===x&&ind[x]&&pop(x)===alpha[m])out.push(x);
        return out;
      };
      function match(A,B){
        // Map vertices of B to distinct adjacent vertices of A.
        if(mode===0){
          const owner=new Map();
          function aug(x,seen){
            for(const u of bits(A&adj[x]))if(!seen.has(u)){
              seen.add(u);if(!owner.has(u)||aug(owner.get(u),seen)){owner.set(u,x);return true}
            }
            return false;
          }
          for(const x of bits(B))assert(aug(x,new Set()),"Hall failure");
          return new Map([...owner].map(([u,x])=>[x,u]));
        }
        const xs=bits(B),map=new Map();
        function dfs(k,used){
          if(k===xs.length)return true;
          const x=xs[k];
          for(const u of bits(A&adj[x]&~used)){map.set(x,u);if(dfs(k+1,used|(1<<u)))return true;map.delete(x)}
          return false;
        }
        assert(dfs(0,0),"backtracking Hall failure");return map;
      }
      function check(layers){
        const q=layers.length,sz=layers.map(pop),ms=[];
        counts.greedyPrefixes++; if(q===3)counts.greedyTriples++;
        for(let j=1;j<q;j++){
          ms[j]=[];
          for(let i=0;i<j;i++){
            const m=match(layers[i],layers[j]);ms[j][i]=m;
            assert(m.size===sz[j]&&new Set(m.values()).size===m.size,"matching size");
            for(const [x,u] of m)assert(((layers[j]>>x)&1)&&((layers[i]>>u)&1)&&((adj[x]>>u)&1),"bad edge");
            counts.pairChecks++;
          }
        }
        if(q===3){
          const f=ms[1][0],g=ms[2][0],h=ms[2][1],F=new Set(f.values()),G=new Set(g.values());
          const overlap=[...F].filter(u=>G.has(u)).length;
          assert(overlap>=sz[1]+sz[2]-sz[0],"slot overlap");counts.slotOverlapChecks++;
          for(const [x,y] of h){assert(f.get(y)!==g.get(x),"triangle in slot matching");counts.noncollisionChecks++}
          for(const [y,u] of f)for(const [x,v] of g)if(u===v)assert(!(adj[x]&(1<<y)),"collision edge is actual edge");
        }
        const used=layers.reduce((x,y)=>x|y,0),neigh=Array.from({length:n},()=>[]);
        let edges=0;
        function add(m){for(const [x,u] of m){assert(!neigh[x].includes(u),"repeated edge");neigh[x].push(u);neigh[u].push(x);edges++}}
        for(let i=1;i<q;i++)add(ms[i][i-1]);add(ms[q-1][0]);
        assert(edges===sz.slice(1).reduce((x,y)=>x+y,sz[q-1]),"edge count");
        assert(bits(used).every(x=>neigh[x].length<=2),"degree two");
        let paths=0;const pathSizes=[];
        if(mode===0){
          const seen=new Set();
          for(const v of bits(used))if(!seen.has(v)){
            const stack=[v],comp=[];seen.add(v);
            while(stack.length){const x=stack.pop();comp.push(x);for(const y of neigh[x])if(!seen.has(y)){seen.add(y);stack.push(y)}}
            if(comp.every(x=>neigh[x].length===2)){assert(comp.length%q===0&&(q!==3||comp.length>=6),"cycle period")}
            else {paths++;pathSizes.push(comp.length);assert(comp.reduce((s,x)=>s+neigh[x].length,0)===2*(comp.length-1),"not a path")}
          }
        }else{
          // Traverse paths from endpoints, then closed cycles from remaining vertices.
          let left=used;
          function trace(v){let m=0,prev=-1,x=v;while(x>=0&&((left>>x)&1)){left^=1<<x;m++;const ys=neigh[x].filter(y=>y!==prev&&((left>>y)&1));prev=x;x=ys.length?ys[0]:-1}return m}
          for(const v of bits(used))if(((left>>v)&1)&&neigh[v].length<2){paths++;pathSizes.push(trace(v))}
          while(left){let v=bits(left)[0],k=trace(v);assert(k%q===0&&(q!==3||k>=6),"cycle traversal period")}
        }
        assert(paths===sz[0]-sz[q-1]&&paths===pop(used)-edges,"exact path count");
        counts.cycleCoverChecks++;
        for(let L=1;L<=n+1;L++){
          assert(pathSizes.filter(s=>s<L).reduce((x,y)=>x+y,0)<=(L-1)*(sz[0]-sz[q-1]),"short path bound");
          counts.shortPathChecks++;
        }
      }
      function recurse(rem,layers){
        if(layers.length>=3)check(layers);
        if(layers.length===6)return;
        for(const A of maxima(rem))recurse(rem&~A,[...layers,A]);
      }
      recurse(full,[]);
    }
  }
  return counts;
}
const first=audit(0),second=audit(1);
if(JSON.stringify(first)!==JSON.stringify(second))throw Error("audit disagreement");
const result={maxN:6,first,second,passed:true,scope:"Finite exact regression only; not a root checker or asymptotic proof."};
if(typeof console!=="undefined")console.log(JSON.stringify(result,null,2));
