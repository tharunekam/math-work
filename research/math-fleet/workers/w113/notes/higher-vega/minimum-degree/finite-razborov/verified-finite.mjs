function replay() {
  const need=(x,why)=>{if(!x)throw Error(why);},pc=m=>{let a=0;for(;m;m&=m-1)a++;return a;};
  const idx=m=>31-Math.clz32(m), byN=Array.from({length:10},()=>({labeled:0,non_independent_target_graphs:0,strict_cases:0})),
    ramsey=Array(10).fill(0);
  const maxN=9;let necessary=0,order29;
  function extended(adj,n,ramseyOnly){
    const N=1<<n,counts=new Uint8Array(N),E=new Uint8Array(N),independent=new Uint8Array(N),best=Array(n+1).fill(Infinity);
    independent[0]=1;best[0]=0;let alpha=0;
    for(let m=1;m<N;m++){const bit=m&-m, j=idx(bit),prev=m-bit;counts[m]=counts[prev]+1;E[m]=E[prev]+pc(adj[j]&prev);
      if(E[m]<best[counts[m]])best[counts[m]]=E[m];
      if(!E[m]){independent[m]=1;alpha=Math.max(alpha,counts[m]);}}
    if(ramseyOnly&&alpha>3)return;
    if(ramseyOnly)ramsey[n]++;
    if(!ramseyOnly||n===8){byN[n].labeled++;if(alpha<Math.floor(n/2))byN[n].non_independent_target_graphs++;
      for(let k=0;k<=Math.floor(n/2);k++){
        const rhs=alpha*Math.max(0,k-alpha);need(2*best[k]<=rhs,'maximum independent source inequality');
        if(k>alpha)byN[n].strict_cases++;
        for(let a=Math.ceil(k/2);a<=alpha;a++){need(2*best[k]<=a*Math.max(0,k-a),'named independent source inequality');necessary++;}
      }}
    if((!ramseyOnly&&n===7)||n===maxN)return;
    for(let m=0;m<N;m++)if(independent[m]){
      if(ramseyOnly){let ok=true;for(let s=(N-1)^m;s;s=(s-1)&((N-1)^m))if(independent[s]&&counts[s]>=3){ok=false;break;}if(!ok)continue;}
      for(let i=0;i<n;i++)if(m>>i&1)adj[i]|=1<<n;
      adj[n]=m;extended(adj,n+1,ramseyOnly);
      for(let i=0;i<n;i++)adj[i]&=N-1;adj[n]=0;}
  }
  extended(Array(9).fill(0),0,false);extended(Array(9).fill(0),0,true);
  need(byN[7].labeled===133501&&ramsey[9]===0&&ramsey[8]>0,'independent Ramsey terminal coverage');
  function exactBlowup(name,rows,weights){
    const d=rows.length,cap=weights.reduce((a,b)=>a+b),maxK=Math.floor(cap/2),opt=Array(maxK+1).fill(Infinity),choice=[],cur=Array(d).fill(0);let visited=0;
    function rec(i,k,cost){
      if(i===d){visited++;if(cost<opt[k]){opt[k]=cost;choice[k]=[...cur];}return;}
      let neighbors=0;for(let j=0;j<i;j++)if(rows[i]>>j&1)neighbors+=cur[j];
      for(let x=0;x<=weights[i]&&x<=maxK-k;x++){cur[i]=x;rec(i+1,k+x,cost+x*neighbors);}cur[i]=0;
    }rec(0,0,0);
    let alpha=0;const byMask=[];
    for(let m=0;m<1<<d;m++){let weigh=0,n=0;for(let i=0;i<d;i++)if(m>>i&1){weigh+=weights[i];n|=rows[i];}if(!(n&m)){alpha=Math.max(alpha,weigh);byMask.push(weigh);}}
    let nonzero=0;for(let k=0;k<=maxK;k++){need(2*opt[k]<=alpha*Math.max(0,k-alpha),'blowup bound');for(const i of byMask)if(2*i>=k)need(2*opt[k]<=i*Math.max(0,k-i),'named blowup');if(opt[k])nonzero++;}
    return {name,n:cap,maximum_independent_mass:alpha,nonindependent_target_sizes:nonzero,integral_occupancy_vectors:visited,exact_minimizing_edge_counts:opt,largest_target_witness:choice[maxK]};
  }
  const R=[594,165,330,660,297,1042,1029,1034,1044,1033,992],w=[3,3,3,3,3,2,2,2,2,2,4];
  order29=exactBlowup('canonical Jin equality, 29 vertices',R,w);need(order29.maximum_independent_mass===10&&order29.exact_minimizing_edge_counts[14]===12,'canonical 29');
  const c5=[18,5,10,20,9],P=[...Array(10)].map((_,i)=>0),twoSets=[];
  for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)twoSets.push(1<<a|1<<b);
  for(let i=0;i<10;i++)for(let j=0;j<10;j++)if(!(twoSets[i]&twoSets[j]))P[i]|=1<<j;
  const samples=[order29,exactBlowup('balanced 25-site blowup of C5',c5,[5,5,5,5,5]),exactBlowup('irregular C5 blowup',c5,[3,5,2,6,5]),
      exactBlowup('Petersen',P,Array(10).fill(1)),exactBlowup('irregular Petersen blowup',P,[2,1,3,1,2,1,1,2,4,2])];
  const residue=[];
  for(let r=0;r<10;r++){
    const t=Math.floor((2*r-1)/5),j=Math.floor(r/2);
    // 25*d0*(floor(n/2)-d0)-n^2. Input n=10u+r, d0=4u+t.
    const lin=25*(4*j-3*t)-20*r,con=25*t*(j-t)-r*r;
    residue.push({r,old_largest_offset:t,excess_numerator_linear:lin,excess_numerator_constant:con,old_top_excluded_for_all_u:lin<=0&&con<=0});
  }
  return {all_labeled_triangle_free_orders_zero_through_seven:byN.slice(0,8),orders_eight_nine_with_independence_at_most_three:ramsey.slice(8),
    covered_nonindependent_eight_vertex_graphs:byN[8].non_independent_target_graphs,actual_named_set_and_cardinality_inequalities:necessary,
    separate_physical_blowups:samples,infinite_original_degree_residue_comparison:residue};
}
console.log(JSON.stringify(replay(),null,2));
