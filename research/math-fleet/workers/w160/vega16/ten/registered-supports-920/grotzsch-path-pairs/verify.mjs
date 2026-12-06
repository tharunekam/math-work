import fs from 'node:fs';

function verifyPathRegion(data) {
  const fail=(b,m)=>{if(!b)throw Error(m)};
  const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
  const size=v=>v.reduce((s,x)=>s+x,0n);
  const reduce=v=>{let g=v.reduce(gcd);return v.map(x=>x/g)};
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0n);
  const rank=M=>{M=M.map(a=>a.map(BigInt));let r=0;
    for(let c=0;c<5;c++){let j=r;while(j<M.length&&!M[j][c])j++;if(j===M.length)continue;
      [M[r],M[j]]=[M[j],M[r]];
      for(let k=r+1;k<M.length;k++)if(M[k][c]){let q=M[k][c],p=M[r][c];M[k]=M[k].map((v,i)=>p*v-q*M[r][i]);const g=M[k].reduce(gcd);if(g)M[k]=M[k].map(x=>x/g)}r++;}
    return r;};
  function det(M){if(!M.length)return 1n;let acc=0n;for(let j=0;j<M.length;j++)if(M[0][j])acc+=(j%2?-1n:1n)*M[0][j]*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)));return acc;}
  const edges=[];for(let i=0;i<5;i++)edges.push([i,(i+1)%5],[i+5,(i+1)%5],[i+5,(i+4)%5],[i+5,10]);
  fail(JSON.stringify(data.groups)===JSON.stringify([[0,1],[2,3,4],[7,9],[5,6,8],[10]]),"group identities");
  const groups=data.groups;
  const cuts=groups.map((_,j)=>groups.map((_,i)=>BigInt(i===j)));cuts.push([1n,-1n,1n,-1n,-1n]);
  // All independent sets, including the nonmaximal ones, give the same closed region.
  const independent=[];for(let M=0;M<2048;M++)if(edges.every(([u,v])=>!(M>>u&1)||!(M>>v&1)))independent.push(M);
  for(const M of independent)if(independent.every(K=>M===K||(M&K)!==M)){
    const q=groups.map(S=>12n-30n*BigInt(S.filter(v=>M>>v&1).length)/BigInt(S.length));
    if(cuts.every(r=>r.join()!==q.join()))cuts.push(q);}
  const expected=new Set();for(let a=0;a<cuts.length;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++){
    const mat=[cuts[a],cuts[b],cuts[c],cuts[d]];
    let v=Array.from({length:5},(_,k)=>(k%2?-1n:1n)*det(mat.map(r=>r.filter((_,j)=>j!==k))));
    if(size(v)===0n)continue;if(size(v)<0n)v=v.map(x=>-x);
    if(cuts.every(q=>dot(v,q)>=0n))expected.add(reduce(v).join(','));}
  const V=data.points.map(p=>p.map(BigInt));
  fail(V.length===expected.size&&new Set(V.map(v=>v.join(','))).size===V.length&&V.every(v=>expected.has(v.join(','))),"all slice vertices");
  // Verify every apex-to-facet step using exact dimension and set incidences.
  const ids=V.map((_,i)=>i),required=[];
  function walk(face,dim){
    fail(rank(face.map(i=>V[i]))===dim+1,"face dimension");
    if(face.length===dim+1)return [face];
    const a=face[0],seen=new Set(),cells=[];
    for(const q of cuts)if(dot(V[a],q)>0n){const facet=face.filter(i=>dot(V[i],q)===0n);
      if(facet.length>=dim&&rank(facet.map(i=>V[i]))===dim&&!seen.has(facet.join(','))){seen.add(facet.join(','));for(const simplex of walk(facet,dim-1))cells.push([a,...simplex]);}}
    fail(cells.length>0,"facets missing");return cells;
  }
  for(const simplex of walk(ids,4))required.push(simplex);
  const canonical=cells=>cells.map(x=>x.slice().sort((a,b)=>a-b).join(',')).sort().join(';');
  fail(canonical(required)===canonical(data.simplices),"initial triangulation");
  const seen=new Set(),positions=new Set();let terminals=0,splits=0,polarized=0,halves=0,maxDepth=0;
  function descend(P,j,path){
    const name=j+':'+path,rec=data.proofs[name];fail(rec&&!seen.has(name),"missing or repeated proof node "+name);seen.add(name);
    if(rec.edge){const [a,b]=rec.edge;fail(a!==b&&Number.isInteger(a)&&Number.isInteger(b)&&a>=0&&a<5&&b>=0&&b<5,"edge index");
      const A=size(P[a]),B=size(P[b]),m=reduce(P[a].map((x,i)=>B*x+A*P[b][i]));
      for(const [d,k] of [b,a].entries())descend(P.map((v,i)=>i===k?m:v),j,path+d);
      splits++;return;}
    terminals++;maxDepth=Math.max(maxDepth,path.length);
    for(const p of P)positions.add(p.join(','));
    const H=rec.halves.map(x=>x.map(BigInt)),W=P.map(p=>6n*size(p)),C=[];
    fail(H.length===5,"five endpoint halves");
    for(let i=0;i<5;i++){const h=H[i],weights=Array(11).fill(0n);for(const [k,S]of groups.entries())for(const v of S)weights[v]=6n*P[i][k]/BigInt(S.length);
      C.push(weights.map((w,v)=>2n*w-h[v]));fail(h.length===11&&size(h)===W[i]&&h.every((x,v)=>0n<=x&&x<=2n*weights[v]),"infeasible endpoint half");halves++;}
    for(let i=0;i<5;i++)for(let j=0;j<5;j++){
      const e=edges.reduce((s,[u,v])=>s+H[i][u]*H[j][v]+H[i][v]*H[j][u]+C[i][u]*C[j][v]+C[i][v]*C[j][u],0n);
      fail(25n*e<=8n*W[i]*W[j],"polarized energy above threshold");polarized++;}
  }
  data.simplices.forEach((simplex,j)=>descend(simplex.map(i=>V[i]),j,''));
  fail(seen.size===Object.keys(data.proofs).length,"extra proof nodes");
  return{independent_sets:independent.length,distinct_halfspaces:cuts.length,polytope_vertices:V.length,initial_simplices:required.length,midpoint_splits:splits,terminal_simplices:terminals,distinct_endpoint_positions:positions.size,feasible_policy_halves:halves,ordered_polarized_checks:polarized,max_bisections:maxDepth};
}

const certificate=JSON.parse(fs.readFileSync(new URL('certificate.json',import.meta.url),'utf8'));
console.log(JSON.stringify(verifyPathRegion(certificate),null,2));

function checkRegisteredScope(base,two,three,sample) {
 const E=base.sourceEdges,G=two.patterns[1].edges,adj=(E,i,j)=>E.some(([a,b])=>(a===i&&b===j)||(a===j&&b===i));
 const targets=Array.from({length:10},(_,t)=>[0,1,7,9].map(i=>(i<5?0:5)+(10+t%5+(t<5?1:-1)*(i%5))%5).sort((a,b)=>a-b).join(','));
 let count=0,maps=0;
 for(let m=0;m<65536;m++){
  const types=two.minimal_support_embeddings.filter(e=>(e.mask&m)===e.mask);
  if(types.some(e=>e.images[0])||!types.some(e=>e.images[1]))continue;
  let n=0;for(const rec of three.g_only_maxima)if((m&rec.mask)===m){
   const primary=new Set(rec.map.filter((_,i)=>i<8&&(m>>i&1)));
   const other=rec.map.filter((_,i)=>i>=8&&(m>>i&1));
   if(!targets.includes([...primary].sort((a,b)=>a-b).join(','))||other.some(i=>primary.has(i)))throw Error("core fibre");
   n++;
  }if(!n)throw Error("uncovered mask");count++;maps+=n;
 }
 const {w,map,mask}=sample,total=w.reduce((a,b)=>a+b);
 if(w.reduce((s,x,i)=>s+(x>0?1<<i:0),0)!==mask)throw Error("support");
 if(!E.every(([i,j])=>!(w[i]&&w[j])||adj(G,map[i],map[j])))throw Error("sample homomorphism");
 const projected=Array(11).fill(0);w.forEach((x,i)=>projected[map[i]]+=x);
 if(projected.join(',')!==[9,9,3,3,3,2,2,8,2,8,10].join(','))throw Error("sample image weights");
 let max=0;for(let m=0;m<65536;m++)if(E.every(([i,j])=>!(m>>i&1)||!(m>>j&1)))max=Math.max(max,w.reduce((s,x,i)=>s+(m>>i&1)*x,0));
 const en=2*E.reduce((s,[i,j])=>s+w[i]*w[j],0),core=w.slice(0,8).reduce((a,b)=>a+b);
 if(5*max>=2*total||2*core<=total||25*en<=4*total*total||w[8]+w[10]+w[12]+w[15]>w[9]+w[11]+w[13]+w[14]||![[8,9],[11,12],[9,14],[12,15]].every(([i,j])=>w[i]+w[j]>0))throw Error("sample hypotheses");
 return{masks:count,map_restrictions:maps,sample_mask:mask,sample_total:total,sample_source_independent_maximum:max,sample_core_mass:core,sample_ordered_energy_ticks:en};
}

const file=name=>JSON.parse(fs.readFileSync(new URL('../all-induced-homomorphisms/'+name,import.meta.url),'utf8'));
console.log(JSON.stringify(checkRegisteredScope(file('certificate.json'),file('two-patterns.json'),file('three-targets.json'),{"mask":48971,"w":[8,8,0,9,0,0,9,0,3,3,2,10,2,3,0,2],"map":[9,7,0,0,0,0,1,0,3,4,5,10,6,2,0,8]}),null,2));
