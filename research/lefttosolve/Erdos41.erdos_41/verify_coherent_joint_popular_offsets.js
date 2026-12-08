// Exact deterministic finite regression for CoherentJointPopularOffsets.md.
// No asymptotic or kernel certification is inferred.
function verifyCoherentJointOffsets(){
 const out={graph_checks:0,graph_edges:0,disjoint_edge_pairs:0,crossing_pairs:0,conditional_slot_configurations:0,conditional_edge_cases:0,genuine_triples:0,raw_pairs:0,signed_swaps:0,offsets:0,native_checks:0,compatibility_pairs:0,compatible_pairs:0,bin_checks:0,graph_trials:0,selected_edges:0,offending_pairs:0,accepted_spacing:0,surviving_edges:0,native_selected_checks:0,mixed_exclusion_checks:0,energy_histogram_records:0,sparse_blocks:0,sparse_common_patterns:0};
 const ok=(x,m)=>{if(!x)throw Error(m)};
 let rng=73918261;const rand=()=>{rng=(Math.imul(1664525,rng)+1013904223)>>>0;return rng/4294967296};
 const shuffle=(arr)=>{arr=[...arr];for(let i=arr.length-1;i>0;i--){let j=Math.floor(rand()*(i+1));[arr[i],arr[j]]=[arr[j],arr[i]]}return arr};
 function mul(a,b,q){let poly={2:3,4:7,8:11,16:19}[q];let r=0;while(b){if(b&1)r^=a;b>>=1;a<<=1;if(a&q)a^=poly}return r}
 function graph(q){let edges=[],adj=Array.from({length:q*q},()=>new Set());for(let x=0;x<q;x++)for(let y=0;y<q;y++)for(let u=0;u<q;u++){let v=y^mul(x,u,q),a=x*q+y,b=u*q+v;edges.push([a,b]);adj[a].add(b)}return{edges,adj}}
 for(const q of [2,4,8]){
  let {edges,adj}=graph(q),E=edges.length,L=0,C=0;
  ok(E===q**3,"edge count");for(const s of adj)ok(s.size===q,"degree");
  for(let i=0;i<adj.length;i++)for(let j=i+1;j<adj.length;j++)ok([...adj[i]].filter(x=>adj[j].has(x)).length<=1,"C4");
  for(const a of edges)for(const b of edges)if(a[0]!==b[0]&&a[1]!==b[1]){L++;if(adj[a[0]].has(b[1]))C++}
  ok(L===q**3*(q**3-2*q+1),"disjoint count");ok(C===q**3*(q-1)**2,"cross count");
  out.graph_checks++;out.graph_edges+=E;out.disjoint_edge_pairs+=L;out.crossing_pairs+=C;
 }
 // Exact conditional four-edge position law; two classes use disjoint slots.
 {
  const q=2,M=8,{edges,adj}=graph(q),pairs=[];
  for(const a of edges)for(const b of edges)if(a[0]!==b[0]&&a[1]!==b[1])pairs.push([a,b]);
  const slotEdge=(a,b,c)=>Math.floor(a/4)===c&&Math.floor(b/4)===c&&adj[a%4].has(b%4);
  const accum=Array.from({length:2},()=>Array.from({length:M},()=>Array(M).fill(0)));let cfg=0;
  for(const [a,b] of pairs)for(const [c,d] of pairs){
   const ls=[a[0],b[0],c[0]+4,d[0]+4],rs=[a[1],b[1],c[1]+4,d[1]+4];
   ok(new Set(ls).size===4&&new Set(rs).size===4,"fixed disjoint");
   const lfree=Array.from({length:M},(_,i)=>i).filter(i=>!ls.includes(i)),rfree=Array.from({length:M},(_,i)=>i).filter(i=>!rs.includes(i));
   for(let i=0;i<M;i++)for(let j=0;j<M;j++)for(let typ=0;typ<2;typ++){
    let L=i<4?[ls[i]]:lfree,R=j<4?[rs[j]]:rfree,n=0;
    for(const x of L)for(const y of R)if(slotEdge(x,y,typ))n++;
    const den=L.length*R.length;ok(16%den===0,"conditional denom");
    accum[typ][i][j]+=16*n/den;
    if(i>=4||j>=4)ok(n*(M-4)<=q*den,"unspecified endpoint conditional bound");
    out.conditional_edge_cases++;
   }
   cfg++;
  }
  ok(cfg===pairs.length**2&&cfg===1600,"E4 configs");
  const denom=cfg*16;
  for(let c=0;c<2;c++){
   let i=2*c,j=i+1;
   ok(accum[c][i][i]===denom&&accum[c][j][j]===denom,"prescribed edge");
   ok(5*accum[c][i][j]===denom&&5*accum[c][j][i]===denom,"cross probability");
   for(let a=0;a<4;a++)for(let b=0;b<4;b++)if(Math.floor(a/2)!==c||Math.floor(b/2)!==c)ok(accum[c][a][b]===0,"wrong class");
  }
  out.conditional_slot_configurations=cfg;
 }
 function donor(p){
  let B=3*p,A=[];
  for(let x=0;x<p;x++){let y=x*x%p,z=y*x%p;A.push(x+B*y+B*B*z+1)}
  return A.sort((a,b)=>a-b);
 }
 function exactB3(A){
  const s=new Set();
  for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
   const z=A[i]+A[j]+A[k];ok(!s.has(z),"not genuine B3");s.add(z);out.genuine_triples++;
  }
 }
 function nativeSets(A){let gaps=new Set(),sums=new Set();for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++){sums.add(A[i]+A[j]);if(i!==j)gaps.add(A[j]-A[i])}return{gaps,sums}}
 function raw(L,H,type){
  let E=[];for(let i=0;i<L.length;i++)for(let j=0;j<H.length;j++)E.push({i,j,x:L[i],y:H[j],z:type==="U"?H[j]+L[i]:H[j]-L[i]});
  ok(new Set(E.map(x=>x.z)).size===E.length,"raw label uniqueness");return E;
 }
 function records(E,zero,gaps){
  const R=new Map();
  for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++){
   let a=E[i],b=E[j];if(a.i===b.i||a.j===b.j)continue;if(a.z<b.z)[a,b]=[b,a];
   let t=a.z-b.z;ok(t>zero,"nonzero proper diff");ok(!gaps.has(t),"native proper diff");out.native_checks++;
   let v=R.get(t);if(!v)R.set(t,v=[]);v.push([a,b]);out.raw_pairs++;
  }
  return R;
 }
 function compare(L,H,gaps,hs,bins=true){
  let E=raw(L,H,"U"),F=raw(L,H,"V"),R=records(E,typeof L[0]==="bigint"?0n:0,gaps),S=records(F,typeof L[0]==="bigint"?0n:0,gaps);
  ok(R.size===S.size,"swap offsets");
  let mapF=new Map(F.map(x=>[x.i+","+x.j,x]));
  for(const [t,U] of R){
   const V=S.get(t);ok(V&&V.length===U.length,"swap histogram");out.offsets++;
   let inc=new Map();for(const r of [...U,...V])for(const e of r)for(const key of ["L"+e.i,"H"+e.j])inc.set(key,(inc.get(key)||0)+1);
   for(const z of inc.values())ok(z<=48,"bounded site incidence");
   for(const [a,b] of U){const x=mapF.get(b.i+","+a.j),y=mapF.get(a.i+","+b.j);ok(x.z-y.z===t,"exact signed swap");out.signed_swaps++}
   for(const h of hs){
    if(t<=h)continue;
    for(const u of U){let bad=0;
     for(const v of V){
      const sites=new Set([...u,...v].flatMap(x=>["L"+x.i,"H"+x.j]));
      const dist=(x,y)=>x>y?x-y:y-x;
      const good=sites.size===8&&u.every(a=>v.every(b=>dist(a.z,b.z)>h));
      out.compatibility_pairs++;if(good)out.compatible_pairs++;else bad++;
     }
     ok(bad<=48+8*(2*Number(h)+1),"compatible-pair exclusion bound");
    }
   }
  }
  if(bins){
   const vals=E.map(e=>e.z).sort((a,b)=>a-b);
   for(const H0 of [1,7,L.length**2,L.length**3,10*L.length**3]){
    let bins=new Map(),lo=vals[0],Bcount=Math.floor((vals[vals.length-1]-lo)/(H0+1))+1;
    for(const x of vals){let b=Math.floor((x-lo)/(H0+1));bins.set(b,(bins.get(b)||0)+1)}
    let pairs=0;for(const n of bins.values())pairs+=n*(n-1)/2;
    ok(2*pairs*Bcount>=(vals.length**2-vals.length*Bcount),"bin Cauchy");
    let prop=0;for(const [t,a] of R)if(t<=H0)prop+=a.length;
    let shared=0;for(let i=0;i<E.length;i++)for(let j=i+1;j<E.length;j++)if((E[i].i===E[j].i||E[i].j===E[j].j)&&Math.abs(E[i].z-E[j].z)<=H0)shared++;
    ok(prop+shared>=pairs,"bin comparison accounting");out.bin_checks++;
   }
  }
  return {R,S};
 }
 function graphOutput(L,H,q,types){
  let l=shuffle(L),r=shuffle(H),{edges}=graph(q);
  return types.map((type,c)=>edges.map(([a,b])=>({x:l[a+c*q*q],y:r[b+c*q*q],z:type==="U"?l[a+c*q*q]+r[b+c*q*q]:r[b+c*q*q]-l[a+c*q*q],type})));
 }
 for(const [p,M] of [[101,8],[127,10],[197,16],[251,20],[293,24]]){
  let A=donor(p),L=A.slice(M-1,2*M-1),H=A.slice(3*M-1,4*M-1),LV=A.slice(5*M-1,6*M-1),HV=A.slice(7*M-1,8*M-1),LU=A.slice(9*M-1,10*M-1),HU=A.slice(11*M-1,12*M-1);
  exactB3([...L,...H,...LV,...HV,...LU,...HU]);
  const {gaps,sums}=nativeSets(A);
  compare(L,H,gaps,[0,1,2,4]);
  let q=1;while(2*(2*q)**2<=M)q*=2;
  const h=Math.floor(M**.25);
  for(let run=0;run<16;run++){
   const [u0,v0]=graphOutput(L,H,q,["U","V"]),[v1,v2]=graphOutput(LV,HV,q,["V","V"]),[u1,u2]=graphOutput(LU,HU,q,["U","U"]);
   const classes=[u0,v0,v1,v2,u1,u2],all=classes.flat();
   for(let i=0;i<classes.length;i++)for(let j=i+1;j<classes.length;j++){
    const S=new Set(classes[i].flatMap(x=>[x.x,x.y]));ok(classes[j].every(x=>!S.has(x.x)&&!S.has(x.y)),"role disjointness");
   }
   const bad=new Set();let offenses=0;
   for(let i=0;i<all.length;i++)for(let j=i+1;j<all.length;j++)if(Math.abs(all[i].z-all[j].z)<=h){bad.add(all[i]);bad.add(all[j]);offenses++}
   out.graph_trials++;out.selected_edges+=all.length;out.offending_pairs+=offenses;
   if(4*offenses>q**3)continue;
   const remain=classes.map(c=>c.filter(e=>!bad.has(e)));ok(remain.every(c=>2*c.length>=q**3),"retention");
   const both=remain.flat(),U=remain[0].concat(remain[4],remain[5]),V=remain[1].concat(remain[2],remain[3]);
   for(let i=0;i<both.length;i++)for(let j=i+1;j<both.length;j++)ok(Math.abs(both[i].z-both[j].z)>h,"surviving spacing");
   for(const C of [U,V]){
    const seen=new Set();
    for(let i=0;i<C.length;i++)for(let j=i+1;j<C.length;j++){let t=Math.abs(C[i].z-C[j].z);if(gaps.has(t)){ok(!seen.has(t),"native cap");seen.add(t);out.native_selected_checks++}}
   }
   for(const a of U)for(const b of V){ok(!sums.has(a.z+b.z)&&!sums.has(a.z-b.z),"mixed exclusion");out.mixed_exclusion_checks+=2}
   for(const a of V)for(const b of V){ok(!gaps.has(a.z+b.z),"gap sum exclusion");out.mixed_exclusion_checks++}
   for(const [X,Y,sign] of [[remain[4],remain[5],1],[remain[2],remain[3],1],[remain[4],remain[2],1],[remain[4],remain[2],-1]]){
    let hist=new Map();for(const a of X)for(const b of Y){let t=a.z+sign*b.z;ok(t>0,"positive auxiliary family");hist.set(t,(hist.get(t)||0)+1);out.energy_histogram_records++}
    let eng=[...hist.values()].reduce((s,x)=>s+x*x,0);ok(hist.size*eng>=(X.length*Y.length)**2,"energy Cauchy");
   }
   out.accepted_spacing++;out.surviving_edges+=both.length;
  }
 }
 // Sparse exact examples have arbitrarily many same-offset patterns despite genuine B3.
 for(const [B,t,nb] of [[32n,1n,7],[128n,13n,6]]){
  let A=[],blocks=[];
  for(let j=0;j<nb;j++){
   let ds=Array.from({length:8},(_,i)=>B**BigInt(8*j+i+1)),[e1,e2,e3,e4,e5,e6,L,H]=ds;
   let a=H+e1,b=L+e2,c=H+e3,d=a+b-c-t,e=H+e4,f=L+e5,g=H+e6,h=t-e+f+g;
   let low=[b,d,f,h],high=[a,c,e,g],sites=[...low,...high];
   ok(new Set(sites).size===8&&low.every(x=>x>0n&&high.every(y=>y>x)),"sparse ranks");
   ok(a+b-c-d===t&&e-f-g+h===t,"planted comparisons");
   ok(!A.length||sites.every(x=>A.every(y=>x>y)),"block order");
   blocks.push({low,high,t});A.push(...sites);out.sparse_blocks++;
  }
  A.sort((a,b)=>a<b?-1:a>b?1:0);exactB3(A);const {gaps}=nativeSets(A);
  for(const B0 of blocks){let {R,S}=compare(B0.low,B0.high,gaps,[0n,t-1n],false);let X=R.get(t)||[],Y=S.get(t)||[];ok(X.length>=2&&Y.length>=2,"planted raw multiple");
   let good=0;for(const u of X)for(const v of Y){let s=new Set([...u,...v].flatMap(e=>["L"+e.i,"H"+e.j]));if(s.size===8&&u.every(a=>v.every(b=>(a.z>b.z?a.z-b.z:b.z-a.z)>t-1n)))good++}
   ok(good>0,"planted compatible same-offset");out.sparse_common_patterns+=good;
  }
 }
 return out;
}
console.log(JSON.stringify(verifyCoherentJointOffsets()));

// Additional planted positive spacing-loss tests with exact integer B3 rows.
function plantedSpacingReplay(){
 const out={genuine_triples:0,planted_trials:0,offending_pairs:0,accepted_positive_deletions:0,surviving_main_common_offsets:0,rejected_main_common_offsets:0};
 const ok=(x,m)=>{if(!x)throw Error(m)};
 const B=128n;
 function block(start,t){
  const P=Array.from({length:16},(_,i)=>B**BigInt(start+i+1)),[e1,e2,e3,e4,e5,e6]=P,L=P[14],H=P[15];
  const a=H+e1,b=L+e2,c=H+e3,d=a+b-c-t,e=H+e4,f=L+e5,g=H+e6,h=t-e+f+g;
  const low=[b,d,L+P[6],L+P[7],f,h,L+P[8],L+P[9]],high=[a,c,H+P[10],H+P[11],e,g,H+P[12],H+P[13]];
  const selected=[];
  for(let cl=0;cl<2;cl++)for(let x=0;x<2;x++)for(let y=0;y<2;y++)for(let u=0;u<2;u++){
   let v=y^(x&u),i=cl*4+x*2+y,j=cl*4+u*2+v;
   selected.push({cl,i,j,z:cl===0?low[i]+high[j]:high[j]-low[i]});
  }
  ok(new Set([...low,...high]).size===16,"distinct planted sites");
  ok(selected.filter(x=>x.cl===0&&x.i===0&&x.j===0)[0].z-selected.filter(x=>x.cl===0&&x.i===1&&x.j===1)[0].z===t,"U planted");
  ok(selected.filter(x=>x.cl===1&&x.i===4&&x.j===4)[0].z-selected.filter(x=>x.cl===1&&x.i===5&&x.j===5)[0].z===t,"V planted");
  return{sites:[...low,...high],selected};
 }
 function genuine(A){
  let s=new Set();
  for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
   const z=A[i]+A[j]+A[k];ok(!s.has(z),"planted spacing row genuine B3");s.add(z);out.genuine_triples++;
  }
 }
 // Both close planted comparisons are deleted, with spacing quota still accepted.
 {
  let A=block(0,1n);genuine(A.sites);let bad=new Set(),count=0;
  for(let i=0;i<A.selected.length;i++)for(let j=i+1;j<A.selected.length;j++){let a=A.selected[i],b=A.selected[j],d=a.z>b.z?a.z-b.z:b.z-a.z;if(d<=1n){bad.add(a);bad.add(b);count++}}
  ok(count===2&&bad.size===4,"exact two planted close comparisons");
  ok(A.selected.filter(x=>x.cl===0&&!bad.has(x)).length===6&&A.selected.filter(x=>x.cl===1&&!bad.has(x)).length===6,"positive-deletion quota");
  out.planted_trials++;out.offending_pairs+=count;out.accepted_positive_deletions++;out.rejected_main_common_offsets++;
 }
 // A compatible main witness at t=13 survives two actual auxiliary offences.
 {
  let A=block(0,13n),C=block(16,1n);genuine([...A.sites,...C.sites]);let all=[...A.selected,...C.selected],bad=new Set(),count=0;
  for(let i=0;i<all.length;i++)for(let j=i+1;j<all.length;j++){let a=all[i],b=all[j],d=a.z>b.z?a.z-b.z:b.z-a.z;if(d<=1n){bad.add(a);bad.add(b);count++}}
  ok(count===2&&bad.size===4&&A.selected.every(e=>!bad.has(e)),"surviving compatible main and positive auxiliary loss");
  for(let c=0;c<2;c++)ok(C.selected.filter(e=>e.cl===c&&!bad.has(e)).length===6,"aux retained quota");
  out.planted_trials++;out.offending_pairs+=count;out.accepted_positive_deletions++;out.surviving_main_common_offsets++;
 }
 return out;
}
console.log(JSON.stringify(plantedSpacingReplay()));
