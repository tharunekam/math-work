'use strict';
function replay(){
  const assert=(x,m)=>{if(!x)throw Error(m)};
  const pc=x=>{let c=0;for(;x;x&=x-1n)c++;return c};
  const par=x=>{let p=0;while(x){p^=1;x&=x-1}return p};
  const C=n=>{
    const V=1<<n,E=[],index=new Map(),F=[],triples=[];
    for(let i=0;i<n;i++)for(let x=0;x<V;x++)if(!(x>>i&1)){
      let k=E.length;E.push({x,y:x^(1<<i),i,bit:1n<<BigInt(k)});index.set(i+":"+x,k);
    }
    const edge=(x,i)=>index.get(i+":"+(x&~(1<<i)));
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<V;x++)if(!(x&((1<<i)|(1<<j)))){
      const ids=[edge(x,i),edge(x^(1<<j),i),edge(x,j),edge(x^(1<<i),j)];
      F.push({i,j,x,ids,mask:ids.reduce((a,k)=>a|E[k].bit,0n)});
    }
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)for(let x=0;x<V;x++)if(!(x&((1<<i)|(1<<j)|(1<<k)))){
      const axes=[i,j,k],all=Array.from({length:8},(_,s)=>axes.reduce((v,a,t)=>v^((s>>t&1)<<a),x)),rims=[];
      for(let a=0;a<4;a++){let u=all[a],v=all[a^7],mask=0n;for(let z of all)if(z!==u&&z!==v)for(let h of axes){let w=z^(1<<h);if(w>z&&w!==u&&w!==v)mask|=E[edge(z,h)].bit}assert(pc(mask)===6,"rim");rims.push(mask)}
      triples.push(rims);
    }
    return {n,V,E,F,edge,triples,valid:g=>F.every(f=>(g&f.mask)!==f.mask)};
  };
  const stats={schema:1,graphs:{},facet_sets:0,matching_cover_checks:0,literal_augmentations:0,unique_witnesses:0,donor_covers:0,assigned_donor_checks:0,stable_graphs:0,rim_bounds:0,zero_deficit_facets:0,maxima:{},multi_axis_families:0,sharp_factor_example:false};
  const maxima=[0,1,3,9,24,56];
  function matching(c,ids){
    const adj=Array.from({length:c.V},()=>[]);
    for(const k of ids){const {x,y}=c.E[k];let u=par(x)?y:x,v=par(x)?x:y;adj[u].push([v,k])}
    const mate=new Map(),left=new Map();
    function aug(u,seen){for(const [v,k] of adj[u])if(!seen.has(v)){seen.add(v);if(!mate.has(v)||aug(mate.get(v)[0],seen)){mate.set(v,[u,k]);return true}}return false}
    for(let u=0;u<c.V;u++)if(!par(u))aug(u,new Set());
    for(const [v,[u,k]] of mate)left.set(u,[v,k]);
    assert(left.size===mate.size,"matching");
    const seenL=new Set(),seenR=new Set(),q=[];
    for(let u=0;u<c.V;u++)if(!par(u)&&!left.has(u)){seenL.add(u);q.push(u)}
    for(let a=0;a<q.length;a++){let u=q[a];for(const [v,k] of adj[u])if(left.get(u)?.[0]!==v&&!seenR.has(v)){seenR.add(v);assert(mate.has(v),"augmenting path");let w=mate.get(v)[0];if(!seenL.has(w)){seenL.add(w);q.push(w)}}}
    const cover=new Set([...Array.from({length:c.V},(_,u)=>u).filter(u=>!par(u)&&!seenL.has(u)),...seenR]);
    assert(cover.size===mate.size,"Konig size");
    assert(ids.every(k=>cover.has(c.E[k].x)||cover.has(c.E[k].y)),"cover");
    stats.matching_cover_checks++;
    return {cover,match:[...mate.values()].map(a=>a[1])};
  }
  function auditFacet(c,g,S,b,ids,cap){
    const keep=k=>!(S>>c.E[k].i&1)&&(c.E[k].x&S)===b;
    let m=0;for(let k=0;k<c.E.length;k++)if(keep(k)&&(g&c.E[k].bit))m++;
    const df=cap-m;assert(df>=0,"facet cap");
    const F=c.F.filter(f=>!(S>>f.i&1)&&!(S>>f.j&1)&&(f.x&S)===b);
    for(let k of ids){assert(keep(k)&&!(g&c.E[k].bit),"free membership");assert(F.every(f=>((g|c.E[k].bit)&f.mask)!==f.mask),"literal free")}
    const {cover,match}=matching(c,ids);
    let sel=0n;
    for(let i=0;i<c.n;i++){
      const a=match.filter(k=>c.E[k].i===i);
      const z=a.filter(k=>!par(c.E[k].x)),o=a.filter(k=>par(c.E[k].x));
      for(let k of z.length>=o.length?z:o)sel|=c.E[k].bit;
    }
    assert(2*pc(sel)>=match.length&&pc(sel)<=df,"augmentation deficit");
    assert(F.every(f=>((g|sel)&f.mask)!==f.mask),"literal augmentation");
    assert(cover.size<=2*df,"cover deficit");
    stats.facet_sets++;stats.literal_augmentations++;
    if(df===0){assert(ids.length===0,"zero deficit releases");stats.zero_deficit_facets++}
    return {cover,df,nu:match.length};
  }
  function inspect(c,g){
    assert(c.valid(g),"input");
    const n=c.n,m=pc(g);stats.graphs[n]=(stats.graphs[n]||0)+1;if(m===maxima[n])stats.maxima[n]=(stats.maxima[n]||0)+1;
    const W=c.E.map(()=>[]);
    for(const f of c.F)if(pc(g&f.mask)===3){const h=f.ids.find(k=>!(g&c.E[k].bit)),j=c.E[h].i===f.i?f.j:f.i;W[h].push({j,donors:f.ids.filter(k=>c.E[k].i===j),others:f.ids.filter(k=>k!==h)})}
    const T=c.E.map((_,k)=>k).filter(k=>W[k].length===1);
    stats.unique_witnesses+=T.length;
    const loads=c.E.map(()=>[]);
    for(const h of T)for(const k of W[h][0].others)loads[k].push(h);
    const D=new Set();let totalDef=0;
    for(let j=0;j<n;j++)for(const b of [0,1<<j]){
      const ids=T.filter(k=>W[k][0].j===j&&(c.E[k].x&(1<<j))===b);
      const r=auditFacet(c,g,1<<j,b,ids,maxima[n-1]);totalDef+=r.df;
      for(const x of r.cover){const k=c.edge(x,j);assert(g&c.E[k].bit,"retained donor");D.add(k)}
      // A separate literal test of all free edges in the restricted facet.
      const free=c.E.map((_,k)=>k).filter(k=>c.E[k].i!==j&&(c.E[k].x&(1<<j))===b&&!(g&c.E[k].bit)&&W[k].every(w=>w.j===j));
      auditFacet(c,g,1<<j,b,free,maxima[n-1]);
    }
    assert(totalDef===2*n*maxima[n-1]-(n-1)*m,"deficit sum");
    assert(D.size<=2*totalDef,"donor cover bound");
    const assigned=new Map();
    for(const h of T){let k=W[h][0].donors.find(k=>D.has(k));assert(k!==undefined,"cover unique witness");assigned.set(k,(assigned.get(k)||0)+1);stats.assigned_donor_checks++}
    stats.donor_covers++;
    const stable=loads.every((a,k)=>a.every((h,i)=>a.slice(i+1).every(l=>!c.valid((g&~c.E[k].bit)|c.E[h].bit|c.E[l].bit))));
    if(m===maxima[n])assert(stable,"maximum stable");
    if(stable){
      stats.stable_graphs++;
      let rims=0;for(const rs of c.triples){const hits=rs.filter(r=>(g&r)===r).length;assert(hits<=1,"unique rim");rims+=hits}
      let collision=loads.reduce((s,a)=>s+a.length*(a.length-1)/2,0);
      assert(2*rims>=collision,"six-rim collision");
      assert(4*D.size*rims>=T.length*T.length-D.size*T.length,"donor-rim bound");
      assert(8*totalDef*rims>=T.length*T.length-2*totalDef*T.length,"deficit-rim bound");
      stats.rim_bounds++;
    }
    // More general restriction: release every missing edge with a nonempty
    // witness-axis set wholly contained in the two frozen directions.
    if(n>=3)for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
      const S=(1<<i)|(1<<j),donors=new Set();let df=0;
      for(const b of [0,1<<i,1<<j,S]){
        const ids=c.E.map((_,k)=>k).filter(k=>!(S>>c.E[k].i&1)&&(c.E[k].x&S)===b&&!(g&c.E[k].bit)&&W[k].length>0&&W[k].every(w=>S>>w.j&1));
        const r=auditFacet(c,g,S,b,ids,maxima[n-2]);df+=r.df;
        for(const x of r.cover)for(const a of [i,j]){const k=c.edge(x,a);if(g&c.E[k].bit)donors.add(k)}
        for(const h of ids)for(const w of W[h])assert(w.donors.some(k=>donors.has(k)),"joint donor cover");
      }
      assert(donors.size<=4*df,"joint cover budget");stats.multi_axis_families++;
    }
  }
  const c2=C(2),c3=C(3),c4=C(4),c5=C(5),q3max=[];
  for(const c of [c2,c3])for(let x=0n;x<(1n<<BigInt(c.E.length));x++)if(c.valid(x)){
    inspect(c,x);if(c.n===3&&pc(x)===9)q3max.push(x);
  }
  // Enumerate every Q4 maximum by its two nine-edge Q3 facets and six rungs.
  const q4max=new Set();
  for(const a of q3max)for(const b of q3max){
    let h=0n;for(let k=0;k<c3.E.length;k++){let e=c3.E[k];if(a&e.bit)h|=c4.E[c4.edge(e.x,e.i)].bit;if(b&e.bit)h|=c4.E[c4.edge(e.x|8,e.i)].bit}
    for(let r=0;r<256;r++)if(pc(BigInt(r))===6){
      let g=h;for(let x=0;x<8;x++)if(r>>x&1)g|=c4.E[c4.edge(x,3)].bit;
      if(c4.valid(g))q4max.add(g);
    }
  }
  assert(q4max.size===8,"Q4 exhaustive maxima");
  for(const g of q4max)inspect(c4,g);
  let seed=0x93aa149c;function random(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed}
  for(const c of [c4,c5]){
    const sample=new Set();for(let s=0;s<100;s++){
      const order=c.E.map((_,k)=>k);for(let i=order.length-1;i>0;i--){let j=random()%(i+1);[order[i],order[j]]=[order[j],order[i]]}
      let g=0n;for(const k of order){const h=g|c.E[k].bit;if(c.valid(h))g=h}
      sample.add(g);const retained=order.filter(k=>g&c.E[k].bit);sample.add(g&~c.E[retained[random()%retained.length]].bit);
    }
    for(const g of sample)if(c.n!==4||!q4max.has(g))inspect(c,g);
  }
  for(const g of [0xb6df79ef7a97e95cbff4n,0x7ed22d7eddbdbedbd7bdn,0xe9c7e73e53ed6fdef679n])inspect(c5,g);
  // Q2 with two opposite retained edges: two free opposite missing edges
  // form a matching of size two but at most one can be added.
  const f=c2.F[0],g=c2.E[f.ids[0]].bit|c2.E[f.ids[1]].bit;
  assert(c2.valid(g)&&f.ids.slice(2).every(k=>c2.valid(g|c2.E[k].bit))&&!c2.valid(f.mask),"sharp factor");
  stats.sharp_factor_example=true;
  return stats;
}
console.log(JSON.stringify(replay()));
