import {readFileSync} from "node:fs";

function verifyReflectionRegion(packet) {
  function demand(condition,detail){if(!condition)throw Error(detail);}
  const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
  const sum=row=>row.reduce((s,x)=>s+x,0n);
  const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0n);
  const primitive=row=>{const d=row.reduce(gcd)||1n;return row.map(x=>x/d)};
  const edges=[];
  for(let j=0;j<5;j++)edges.push([j,(j+1)%5],[5+j,(j+1)%5],[5+j,(j+4)%5],[5+j,10]);
  const groups=packet.groups,n=groups.length;
  demand(JSON.stringify(groups)===JSON.stringify([[0,1],[2,4],[3],[7,9],[5,6],[8],[10]]),"reflection classes");
  const rows=groups.map((_,j)=>groups.map((_,i)=>BigInt(j===i)));
  const path=new Set([7,1,0,9]);
  rows.push(groups.map(g=>2n*BigInt(g.filter(j=>path.has(j)).length)-BigInt(g.length)).map((c,i)=>2n*c/BigInt(groups[i].length)));
  const independent=Array.from({length:2048},(_,i)=>i).filter(m=>edges.every(([u,v])=>!(m>>u&1)||!(m>>v&1)));
  const maximal=independent.filter(m=>independent.every(k=>m===k||(m&k)!==m));
  for(const m of maximal){
    const row=groups.map(g=>4n-10n*BigInt(g.filter(j=>m>>j&1).length)/BigInt(g.length));
    if(!rows.some(r=>r.join(',')===row.join(',')))rows.push(row);
  }
  function determinant(M){
    const a=M.map(r=>r.slice());let prev=1n,sign=1n;
    for(let k=0;k<a.length-1;k++){
      let t=k;while(t<a.length&&a[t][k]===0n)t++;
      if(t===a.length)return 0n;
      if(t!==k){[a[k],a[t]]=[a[t],a[k]];sign=-sign;}
      const w=a[k][k];
      for(let i=k+1;i<a.length;i++)for(let j=k+1;j<a.length;j++){
        const v=a[i][j]*w-a[i][k]*a[k][j];demand(v%prev===0n,"determinant exact division");a[i][j]=v/prev;
      }
      prev=w;
    }
    return sign*a.at(-1).at(-1);
  }
  const exact=new Set();let intersections=0;
  function combinations(picked,start){
    if(picked.length<n-1){for(let i=start;i<=rows.length-(n-1-picked.length);i++)combinations([...picked,rows[i]],i+1);return;}
    intersections++;
    let v=groups.map((_,i)=>(i%2?-1n:1n)*determinant(picked.map(r=>r.filter((_,j)=>i!==j))));
    if(sum(v)===0n)return;if(sum(v)<0n)v=v.map(a=>-a);
    if(rows.every(r=>dot(r,v)>=0n))exact.add(primitive(v).join(','));
  }
  combinations([],0);
  const points=packet.vertices.map(p=>p.map(BigInt)),keys=points.map(p=>p.join(','));
  demand(exact.size===keys.length&&new Set(keys).size===keys.length&&keys.every(k=>exact.has(k)),"polytope vertices");
  function rank(ids){
    const a=ids.map(i=>points[i].slice());let j=0;
    for(let col=0;col<n&&j<a.length;col++){let k=j;while(k<a.length&&a[k][col]===0n)k++;if(k===a.length)continue;
      [a[j],a[k]]=[a[k],a[j]];
      for(let i=j+1;i<a.length;i++)if(a[i][col]!==0n){const u=a[i][col],v=a[j][col];a[i]=primitive(a[i].map((x,z)=>v*x-u*a[j][z]));}j++;}
    return j;
  }
  const R=rows.map(r=>new Set(points.map((p,i)=>dot(p,r)===0n?i:-1).filter(i=>i>=0)));
  const key=s=>s.slice().sort((a,b)=>a-b).join(',');
  function triangulate(ids,dim){
    demand(rank(ids)===dim+1,"face dimension");if(ids.length===dim+1)return [ids];
    const dedup=new Map();
    for(const active of R){const f=ids.filter(i=>active.has(i));if(f.length>=dim&&f.length<ids.length&&rank(f)===dim)dedup.set(key(f),f);}
    const fac=[...dedup.values()].map(v=>({v,set:new Set(v)}));
    let apex=-1,best=-1;for(const v of ids){const score=fac.reduce((s,f)=>s+(f.set.has(v)?f.v.length:0),0);if(score>best){best=score;apex=v;}}
    const cells=fac.filter(f=>!f.set.has(apex)).flatMap(f=>triangulate(f.v,dim-1).map(v=>[apex,...v]));
    demand(cells.length>0,"facet cone missing");return cells;
  }
  const expected=triangulate(points.map((p,i)=>i),n-1).map(key).sort();
  demand(expected.join(';')===packet.simplices.map(key).sort().join(';'),"maximal simplices");
  demand(packet.trees.length===packet.simplices.length,"tree count");
  const bank=packet.half_bank.map(v=>v.map(BigInt));
  let leaves=0,splits=0,checks=0,halfChecks=0,maxDepth=0;const positions=new Set(),usedBank=new Set(),signatures=new Set();
  packet.simplices.forEach((s,root)=>{
    const tree=packet.trees[root];let at=0;
    function descend(P,d){
      const record=tree[at++];
      demand(record!==undefined,"truncated tree");
      if(typeof record==='number'){
        const edge=-1-record,a=Math.floor(edge/n),b=edge%n;
        demand(record<0&&a<b&&a>=0&&b<n,"malformed split");
        const A=sum(P[a]),B=sum(P[b]),mid=primitive(P[a].map((v,i)=>B*v+A*P[b][i]));
        descend(P.map((v,i)=>i===b?mid:v),d+1);descend(P.map((v,i)=>i===a?mid:v),d+1);splits++;return;
      }
      demand(record.length===n,"wrong number of policy halves");leaves++;maxDepth=Math.max(maxDepth,d);
      const H=[],Y=[],W=[];
      for(let i=0;i<n;i++){
        const idx=record[i];demand(Number.isInteger(idx)&&idx>=0&&idx<bank.length,"half index");usedBank.add(idx);
        const h=bank[idx],p=P[i],w=Array(11).fill(0n);for(const [j,g] of groups.entries())for(const v of g)w[v]=6n*p[j]/BigInt(g.length);
        const t=6n*sum(p);demand(h.length===11&&sum(h)===t&&h.every((v,k)=>0n<=v&&v<=2n*w[k]),"endpoint capacities");
        positions.add(p.join(','));H.push(h);Y.push(w.map((v,k)=>2n*v-h[k]));W.push(t);halfChecks++;
      }
      for(let i=0;i<n;i++)for(let j=0;j<n;j++){
        // The same ordered pair of weighted endpoint policies may occur in adjacent cells.
        const cacheKey=P[i].join(',')+'@'+record[i]+'/'+P[j].join(',')+'@'+record[j];
        if(!signatures.has(cacheKey)){
          let e=0n;for(const [u,v] of edges)e+=H[i][u]*H[j][v]+H[i][v]*H[j][u]+Y[i][u]*Y[j][v]+Y[i][v]*Y[j][u];
          demand(25n*e<=8n*W[i]*W[j],"paired polarized inequality");signatures.add(cacheKey);
        }checks++;
      }
    }
    descend(s.map(i=>points[i]),0);demand(at===tree.length,"unconsumed tree nodes");
  });
  demand(usedBank.size===bank.length,"unused half-bank entries");
  return{dimension:n-1,independent_sets:independent.length,maximal_independent_sets:maximal.length,distinct_halfspaces:rows.length,hyperplane_intersections:intersections,initial_vertices:points.length,initial_simplices:expected.length,midpoint_splits:splits,terminal_simplices:leaves,max_depth:maxDepth,distinct_parametric_vertices:positions.size,distinct_integer_halves:bank.length,half_feasibility_checks:halfChecks,ordered_polarized_conditions:checks,distinct_weighted_polarized_checks:signatures.size};
}

const packet=JSON.parse(readFileSync(new URL("./certificate.json",import.meta.url),"utf8"));
console.log(JSON.stringify(verifyReflectionRegion(packet),null,2));
