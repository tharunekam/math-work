/** Exact rectangle packing by precedence SAT and a weighted path oracle.
 * Each pair needs a horizontal or vertical strict separation. The two
 * transitive precedence relations have an integral realization in the square
 * exactly when their longest oriented chains fit. A failed model supplies
 * small clauses from actual overlong chains. No coordinate grid is encoded.
 */
export function precedencePacking(side,inventory,library,options={}) {
  const n=inventory.length,begin=Date.now();
  if(!Number.isInteger(side)||side<1||!n||new Set(inventory.map(p=>p[0])).size!==n||
     inventory.some(([id,a,b])=>![id,a,b].every(Number.isInteger)||a<1||b<a||b>side))throw Error('invalid rectangle inventory');
  const solver=new library.MinisatSolver(),variable=()=>solver.new_var()+1,one=variable();
  solver.add_clause([one]);let clauses=1;
  function clause(...ls){
    if(ls.includes(one))return;const a=[...new Set(ls.filter(x=>x!==-one))];
    if(a.some(x=>a.includes(-x)))return;solver.add_clause(a);clauses++;
  }
  const wide=inventory.map(([,a,b])=>a===b?-one:variable());
  const symmetry=options.breakSymmetry??!options.seedOrder;
  if(symmetry)clause(-wide[0]);
  const rel=Array.from({length:2},()=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?-one:variable())));
  const comparable=Array.from({length:2},()=>Array.from({length:n},()=>Array(n).fill(-one)));
  for(let i=0;i<n;i++)for(let j=0;j<i;j++){
    for(let a=0;a<2;a++){
      const p=variable();comparable[a][i][j]=p;comparable[a][j][i]=p;
      clause(-rel[a][i][j],p);clause(-rel[a][j][i],p);clause(-p,rel[a][i][j],rel[a][j][i]);
    }
    clause(rel[0][i][j],rel[0][j][i],rel[1][i][j],rel[1][j][i]);
    for(const a of rel)clause(-a[i][j],-a[j][i]);
  }
  if(n>1&&symmetry){clause(-rel[0][1][0]);clause(-rel[1][1][0]);}
  for(const a of rel)for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(j!==i)
    for(let k=0;k<n;k++)if(k!==i&&k!==j)clause(-a[i][j],-a[j][k],a[i][k]);
  if(options.intervalOrders!==false){
    // In a real arrangement, a rectangle ending earlier precedes every
    // rectangle preceded by one ending later. Thus the successor sets of
    // any two rectangles are comparable by inclusion on each axis.
    for(const a of rel)for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const early=variable();
      for(let k=0;k<n;k++){
        clause(-early,-a[j][k],a[i][k]);clause(early,-a[i][k],a[j][k]);
      }
    }
  }
  const through=options.throughAnchors??[],lineWork=[];
  let seeded=null;
  if(options.seedOrder){
    const {tiles,margin=0,mode='any',fixOrientations=false,maxBroken=0}=options.seedOrder;
    if(!Number.isInteger(margin)||margin<0||!Number.isInteger(maxBroken)||maxBroken<0||!['all','any'].includes(mode))throw Error('invalid seed relation mode');
    const byId=new Map(tiles.map(p=>[p[0],p]));
    if(tiles.length!==n||byId.size!==n)throw Error('seed inventory mismatch');
    const poses=inventory.map(([id,a,b])=>{
      const p=byId.get(id);
      if(!p||Math.min(p[3],p[4])!==a||Math.max(p[3],p[4])!==b||
        p.slice(1).some(v=>!Number.isInteger(v))||p[1]<0||p[2]<0||p[1]+p[3]>side||p[2]+p[4]>side)throw Error('invalid seed pose');
      return p;
    });
    let directed=0,pairClauses=0;const exceptions=[];
    for(let i=0;i<n;i++){
      if(fixOrientations)clause(poses[i][3]===inventory[i][1]?-wide[i]:wide[i]);
      for(let j=0;j<i;j++){
        const candidates=[];
        for(let a=0;a<2;a++){
          const start=a+1,dim=a+3,p=poses[i],q=poses[j];
          if(q[start]-p[start]-p[dim]>=margin)candidates.push(rel[a][i][j]);
          if(p[start]-q[start]-q[dim]>=margin)candidates.push(rel[a][j][i]);
        }
        if(!candidates.length)continue;directed+=candidates.length;pairClauses++;
        const exception=maxBroken?variable():-one;
        if(maxBroken)exceptions.push(exception);
        if(mode==='all')for(const lit of candidates)clause(exception,lit);else clause(exception,...candidates);
      }
    }
    if(maxBroken>0&&maxBroken<exceptions.length){
      // Sequential cardinality: threshold j means at least j exception
      // variables from the processed prefix. Forbid threshold K+1.
      let thresholds=[one];
      for(const ex of exceptions){
        if(thresholds.length>maxBroken)clause(-ex,-thresholds[maxBroken]);
        const next=[one];
        for(let j=1;j<=Math.min(maxBroken,thresholds.length);j++){
          const q=variable();next.push(q);
          if(j<thresholds.length)clause(-thresholds[j],q);
          clause(-ex,-thresholds[j-1],q);
        }
        thresholds=next;
      }
    }
    seeded={margin,mode,fixOrientations,maxBroken,directed,pairClauses};
  }
  if(through.length){
    if(inventory.reduce((s,p)=>s+p[1]*p[2],0)!==side*side)throw Error('through-lines require exact area');
    if(!options.lineEncoder)throw Error('missing exact-sum encoder');
    for(const i of through){
      if(!Number.isInteger(i)||i<0||i>=n)throw Error('invalid anchor index');
      for(const a of [0,1]){
        // A line through the interior of this rectangle selects pairwise
        // disjoint projections on a and overlapping projections on 1-a.
        const hit=inventory.map((_,j)=>j===i?one:variable());
        for(let j=0;j<n;j++)for(let k=0;k<j;k++){
          clause(-hit[j],-hit[k],comparable[a][j][k]);
          clause(-hit[j],-hit[k],-comparable[1-a][j][k]);
        }
        const shapes=inventory.map(([,short,long],j)=>{
          const test={start:()=>-one,end:()=>hit[j]};
          return {short,long,wide:wide[j],x:test,y:test};
        });
        lineWork.push(options.lineEncoder({S:side,shapes,variable,clause,one},[[1-a,0]]));
      }
    }
  }
  let models=0,learned=0,preloaded=0;
  const seen=new Set;
  function overlong(axis,chain,dims){
    // Transitivity lets us retain just the largest members of this chain.
    const largest=chain.slice().sort((a,b)=>dims[b]-dims[a]),keep=new Set();let sum=0;
    for(const i of largest){keep.add(i);sum+=dims[i];if(sum>side)break;}
    if(sum<=side)return;
    const nodes=chain.filter(i=>keep.has(i)),lits=[];
    // Pairwise comparable members of a finite partial order are a chain;
    // this one clause simultaneously excludes all permutations of its labels.
    for(let j=0;j<nodes.length;j++)for(let k=0;k<j;k++)lits.push(-comparable[axis][nodes[j]][nodes[k]]);
    let needed=side-nodes.reduce((s,i)=>s+inventory[i][1],0);
    if(needed>=0)for(const i of nodes.filter(i=>dims[i]>inventory[i][1]).sort((a,b)=>
      (inventory[b][2]-inventory[b][1])-(inventory[a][2]-inventory[a][1]))){
      lits.push(axis===0?-wide[i]:wide[i]);needed-=inventory[i][2]-inventory[i][1];if(needed<0)break;
    }
    if(needed>=0)throw Error('unexplained overlong chain');
    const key=lits.slice().sort((a,b)=>a-b).join(',');
    if(!seen.has(key)){seen.add(key);clause(...lits);learned++;}
  }
  // Every impossible two-element chain follows immediately from its extents.
  for(const axis of [0,1])for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    for(const u of [inventory[i][1],inventory[i][2]])for(const v of [inventory[j][1],inventory[j][2]]){
      if(u+v<=side)continue;
      const dims=[];dims[i]=u;dims[j]=v;overlong(axis,[i,j],dims);overlong(axis,[j,i],dims);
    }
  }
  // Preload small over-capacity cliques. Only minimal choices of long
  // orientations are needed; larger choices trigger the same conflict.
  const maxClique=options.preloadClique??3;
  function preload(nodes,from){
    if(nodes.length>=3){
      const base=nodes.reduce((s,i)=>s+inventory[i][1],0),delta=nodes.map(i=>inventory[i][2]-inventory[i][1]);
      for(let m=0;m<1<<nodes.length;m++){
        let width=base,min=Infinity;
        for(let j=0;j<nodes.length;j++)if(m&(1<<j)){width+=delta[j];min=Math.min(min,delta[j]);}
        if(width<=side||width-min>side)continue;
        const dims=[];for(let j=0;j<nodes.length;j++){const i=nodes[j];dims[i]=inventory[i][1]+(m&(1<<j)?delta[j]:0);}
        overlong(0,nodes,dims);overlong(1,nodes,dims);
      }
    }
    if(nodes.length<maxClique)for(let i=from;i<n;i++)preload([...nodes,i],i+1);
  }
  if(maxClique>5)throw Error('clique preload limit exceeds five');
  if(maxClique>=3)preload([],0);
  preloaded=learned;
  const maxModels=options.maxModels??10000,limitMs=options.limitMs??30000;let status='UNKNOWN',tiles=null;
  try {
    options.beforeSolve?.();
    while(models<maxModels&&Date.now()-begin<limitMs){
      if(!solver.solve()){status='UNSAT';break;}
      const model=solver.get_model().slice(),value=l=>(model[Math.abs(l)-1]===1)===(l>0);
      const dimensions=inventory.map(([,a,b],i)=>value(wide[i])?[b,a]:[a,b]);
      const starts=[],last=learned;let fits=true;models++;
      for(let axis=0;axis<2;axis++){
        const dims=dimensions.map(x=>x[axis]),before=rel[axis].map(row=>row.map(value));
        const pred=Array.from({length:n},(_,j)=>Array.from({length:n},(_,i)=>i).filter(i=>before[i][j]));
        const order=pred.map((p,i)=>[p.length,i]).sort((a,b)=>a[0]-b[0]).map(p=>p[1]);
        const path=Array(n),end=Array(n).fill(0);
        for(const i of order){let best=-1;
          for(const j of pred[i])if(best<0||end[j]>end[best])best=j;
          if(best>=0&&!path[best])throw Error('cyclic precedence graph');
          path[i]=best>=0?[...path[best],i]:[i];end[i]=(best>=0?end[best]:0)+dims[i];
          if(end[i]>side){fits=false;overlong(axis,path[i],dims);}
        }
        starts.push(end.map((e,i)=>e-dims[i]));
      }
      if(fits){tiles=inventory.map(([id],i)=>[id,starts[0][i],starts[1][i],...dimensions[i]]);status='SAT';break;}
      if(last===learned)throw Error('infeasible precedence model repeated without a new clause');
    }
  } catch(e) {if(e?.message!=='solver time limit')throw e;}
  finally{options.afterSolve?.();solver.delete();}
  return {status,tiles,models,learned,preloaded,clauses,...(seeded?{seeded}:{}),...(lineWork.length?{lineWork}:{}),elapsedMs:Date.now()-begin};
}
