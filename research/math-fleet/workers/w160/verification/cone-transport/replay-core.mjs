export function replay(packet, geometry, triangulation, symmetries) {
  const reject=(message)=>{throw Error("Invalid cone certificate: "+message);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const root=packet.root, coords=packet.S, cells=triangulation.simplices, V=geometry.vertices;
  if(!Number.isInteger(root)||!cells[root]||coords.length!==new Set(coords).size||
     coords.some(i=>!Number.isInteger(i)||i<0||i>=10))reject("root/coordinate support");
  const M=BigInt, A=symmetries.automorphisms, G=geometry.graphs.find(g=>g.key===geometry.target);
  const key=(a,b)=>a<b?a+","+b:b+","+a, edges=new Set(G.edges.map(([a,b])=>key(a,b)));
  const mats={}, used=new Set();
  let rowChecks=0,coordinates=0,emitted=0,leaves=0,duals=0,ordinary=0,maxDepth=0;
  for(const [id,m] of Object.entries(packet.matrices)) {
    if(id!==m.donor+"/"+m.action||!cells[m.donor]||!A[m.action]||!Number.isSafeInteger(m.D)||m.D<=0)reject("matrix binding");
    const d=M(m.D), pm=A[m.action];
    if(pm.length!==10||new Set(pm).size!==10||pm.some((v,i)=>pm[v]!==i)||
       !G.edges.every(([a,b])=>edges.has(key(pm[a],pm[b]))))reject("graph automorphism");
    if(m.m.length!==10||m.m.some(r=>r.length!==10||!r.every(Number.isSafeInteger)))reject("matrix dimensions");
    const C=m.m.map(r=>r.map(M));
    for(let i=0;i<10;i++){
      if(C[i].reduce((s,v)=>s+v,0n)!==d)reject("row sum");rowChecks++;
      for(let j=0;j<10;j++) {
        const v=C[i].reduce((s,x,k)=>s+x*M(V[cells[m.donor][k]][j]),0n);
        if(v!==d*M(V[cells[root][i]][pm[j]]))reject("endpoint identity");coordinates++;
      }
    }
    mats[id]=C;
  }
  const axes=coords.map((_,i)=>coords.map((__,j)=>i===j?1n:0n));
  function go(node,rows,depth){
    if(!node||typeof node!=="object")reject("missing branch");maxDepth=Math.max(maxDepth,depth);
    if("c" in node){
      if(!same(Object.keys(node).sort(),["c","no","yes"])||node.c.length!==coords.length||
         !node.c.every(Number.isSafeInteger)||!node.c.some(v=>v!==0))reject("invalid decision");
      const f=node.c.map(M);go(node.yes,[...rows,f],depth+1);go(node.no,[...rows,f.map(x=>-x)],depth+1);return;
    }
    const id=node.donor+"/"+node.action,C=mats[id];if(!C)reject("missing donor");used.add(id);leaves++;
    const required=[];
    for(let k=0;k<10;k++){
      const col=C.map(r=>r[k]);
      if(col.every(x=>x>=0n)){ordinary++;continue;}
      if(col.some((v,i)=>v<0n&&!coords.includes(i)))reject("negative coordinate outside support");
      const proof=node.dual[k];required.push(String(k));if(!proof)reject("missing multiplier");
      const D=M(proof.denominator);if(D<=0n)reject("nonpositive denominator");
      const sum=coords.map(()=>0n),inds=new Set();
      for(const [j,value] of proof.weights){
        if(!Number.isInteger(j)||j<0||j>=rows.length||inds.has(j))reject("multiplier index");inds.add(j);
        const x=M(value);if(x<=0n)reject("multiplier sign");for(let l=0;l<sum.length;l++)sum[l]+=x*rows[j][l];
      }
      for(let l=0;l<sum.length;l++)if(sum[l]!==D*col[coords[l]])reject("dual equality");duals++;
    }
    if(!same(required.sort(),Object.keys(node.dual).sort()))reject("extra dual row");emitted+=10;
  }
  go(packet.tree,axes,0);
  if(used.size!==Object.keys(mats).length)reject("unused donor");
  return {root,coordinates:coords,distinct_donor_matrices:used.size,leaves,max_depth:maxDepth,
          verified_row_sums:rowChecks,verified_endpoint_coordinates:coordinates,
          nonnegative_columns:ordinary,verified_integer_duals:duals,total_leaf_columns:emitted};
}
