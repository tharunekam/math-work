function search(files,N=4096) {
  const assert=(b,m)=>{if(!b)throw Error(m)};
  const mod=(a,p)=>((a%p)+p)%p;
  const ps=[11,17,29,307,311,313,317,331,337,347,349,353,359,367];
  const rs=[7,9,10], groups=[];
  const mat=s=>s.trim().slice(1,-1).split(";").map(t=>t.split(",").map(Number));
  const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
  const mv=(A,v)=>A.map(a=>dot(a,v));
  const transpose=A=>A[0].map((_,i)=>A.map(row=>row[i]));
  const get=p=>JSON.parse(files[p].text);
  const obs=get("triad_image.json").obstructions;
  for(const r of rs){
    let base=get("base"+r+".json"),loc=get("local"+r+".json"),D=BigInt(files["base"+r+".json"].text.match(/"D"\s*:\s*(\d+)/)[1]);
    let [U,Q]=files["gram"+r+".log"].text.split("\n").slice(0,2).map(mat);
    let H=transpose(loc.kernel), R=r===7?loc.representatives:[loc.coset], T=U.map(row=>loc.kernel.map(k=>dot(row,k)));
    let shifts=R.map(q=>mv(U,q));
    assert(base.ordinary.length===r && ps.every(p=>D%BigInt(p)!==0n),"bad prime or rank");
    groups.push({r,D,G:base.ordinary,U,Q,H,R,T,shifts});
  }
  // xorshift32, explicitly bounded finite sampling without replacement.
  let seed=0x91e4025b;
  function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%n}
  function field(p){
    const inv=Array(p).fill(0);inv[1]=1;
    for(let a=2;a<p;a++)inv[a]=mod(-Math.floor(p/a)*inv[p%a],p);
    function add(P,Q){
      if(P===null)return Q;if(Q===null)return P;
      let [x,y]=P,[z,w]=Q;if(x===z&&mod(y+w,p)===0)return null;
      let s=x===z?mod(3*x*x*inv[mod(2*y,p)],p):mod((w-y)*inv[mod(z-x,p)],p);
      let a=mod(s*s-x-z,p);return [a,mod(s*(x-a)-y,p)];
    }
    function mul(P,n){if(n<0)return mul(P===null?null:[P[0],mod(-P[1],p)],-n);let Q=null;while(n){if(n%2)Q=add(Q,P);P=add(P,P);n=Math.floor(n/2)}return Q}
    function reduce(P){
      let [x,y]=P.map(s=>s.split("/").map(BigInt));
      const bp=BigInt(p), red=a=>Number((a%bp+bp)%bp);
      if((x[1]??1n)%bp===0n){assert((y[1]??1n)%bp===0n,"asymmetric pole");return null}
      assert((y[1]??1n)%bp!==0n,"asymmetric pole");
      return [mod(red(x[0])*inv[red(x[1]??1n)],p),mod(red(y[0])*inv[red(y[1]??1n)],p)];
    }
    function lin(G,v){let P=null;for(let i=0;i<v.length;i++)P=add(P,mul(G[i],v[i]));return P}
    function ratio(P,d){if(P===null)return p-1;let a=mod(36*d+P[1],p),b=mod(36*d-P[1],p);assert(a||b,"zero projective pair");return b?mod(a*inv[b],p):p}
    function target(a,b){if((a===0&&b===p)||(a===p&&b===0))return -1;if(a===0||b===0)return p;if(a===p||b===p)return 0;return inv[a*b%p]}
    function direct(a,b,c){const pair=x=>x===p?[1,0]:[x,1];let [x,y,z]=[a,b,c].map(pair);return mod(x[0]*y[0]*z[0]-x[1]*y[1]*z[1],p)===0}
    // Exhaustive validation of the inverse rule against homogeneous cross multiplication.
    for(let a=0;a<=p;a++)for(let b=0;b<=p;b++){let t=target(a,b);assert(t===-1?(direct(a,b,0)&&direct(a,b,p)&&direct(a,b,1)):direct(a,b,t),"inverse rule");if(t!==-1){let wrong=(t+1)%(p+1);assert(!direct(a,b,wrong),"nonunique target")}}
    return {p,add,mul,reduce,lin,ratio,target,direct};
  }
  const fs=ps.map(field), arrays=[];
  for(const g of groups){
    const seen=new Set(),A=[];
    const tables=fs.map(f=>{
      const d=Number(g.D%BigInt(f.p)), G=g.G.map(f.reduce);
      for(const P of G)if(P)assert(mod(P[1]*P[1]-P[0]**3+432*d*d,f.p)===0,"generator not on curve");
      const native=transpose(g.T).map(v=>f.lin(G,v));
      return {f,d,G,shift:g.shifts.map(v=>f.lin(G,v)),steps:native.map(P=>[-2,-1,0,1,2].map(k=>f.mul(P,k)))}
    });
    while(A.length<N){
      const j=rand(g.R.length),z=Array.from({length:g.r},()=>rand(5)-2),key=j+":"+z.join(",");
      if(seen.has(key))continue;seen.add(key);
      const q=mv(g.H,z).map((x,i)=>x+g.R[j][i]),v=mv(g.U,q),height=dot(q,mv(g.Q,q));
      assert(v.every((x,i)=>x===g.shifts[j][i]+dot(g.T[i],z)),"basis mismatch");
      const labels=tables.map(({f,d,G,shift,steps})=>{
        let P=shift[j];for(let k=0;k<g.r;k++)P=f.add(P,steps[k][z[k]+2]);
        if(A.length<12){let Q=f.lin(G,v);assert(JSON.stringify(P)===JSON.stringify(Q),"native/ordinary mismatch")}
        return f.ratio(P,d)
      });
      A.push({j,z,q,v,height,labels});
    }
    arrays.push(A)
  }
  // Hash-trie over four prime ratios. Wildcard follows all children.
  // Every actual candidate from the sampled lists is included, even 0/infinity cases.
  const L=4,trie=new Map();
  for(let i=0;i<N;i++){let node=trie;for(let j=0;j<L;j++){let x=arrays[0][i].labels[j];if(!node.has(x))node.set(x,j===L-1?[]:new Map());node=node.get(x)}node.push(i)}
  let counts=Array(ps.length-L+1).fill(0),badOld=0,pastTwo=0,wildPair=0,visited=0;
  let final=[],best=[],topCount=0,curBest=-1;
  function oldPass(rows){for(let o of obs){let labs=rows.map((row,j)=>{let ax=o.axes[j],l=0;for(let k=0;k<row.v.length;k++){let n=mod(row.v[k],o.m);for(let t=0;t<n;t++)l=ax.addition_table[l][ax.generator_labels[k]]}return l});if(o.forbidden.some(b=>b.every((x,i)=>x===labs[i])))return false}return true}
  let target=Array(L).fill(0);
  function visit(node,depth,b,c){
    if(depth===L){for(let i of node){
      counts[0]++;
      const a=arrays[0][i], rows=[a,b,c];let k=L;
      // Direct homogeneous verification at the join primes, independently of trie decisions.
      for(let j=0;j<L;j++)assert(fs[j].direct(a.labels[j],b.labels[j],c.labels[j]),"bad join");
      while(k<ps.length&&fs[k].direct(a.labels[k],b.labels[k],c.labels[k])){counts[k-L+1]++;k++}
      if(k===ps.length){final.push(rows);continue}
      if(k>=L+2&&oldPass(rows)){
        if(k>curBest){curBest=k;best=[];topCount=0}
        if(k===curBest){topCount++;if(best.length<10)best.push({first_failure:ps[k],rows:rows.map(({j,z,q,v,height,labels})=>({j,z,q,v,height,labels}))})}
      }
    }return}
    const t=target[depth];if(t===-1){for(let sub of node.values())visit(sub,depth+1,b,c)}else{let sub=node.get(t);if(sub)visit(sub,depth+1,b,c)}
  }
  for(let b of arrays[1])for(let c of arrays[2]){
    visited++;let any=false;for(let j=0;j<L;j++){target[j]=fs[j].target(b.labels[j],c.labels[j]);if(target[j]===-1)any=true}
    if(any)wildPair++;visit(trie,0,b,c)
  }
  // Independent brute check: compare direct triple enumeration and target-index join
  // on a separate prefix, including all boundary cases.
  let brute=0,joined=0,W=32;
  for(let a of arrays[0].slice(0,W))for(let b of arrays[1].slice(0,W))for(let c of arrays[2].slice(0,W)){
    let d=true,t=true;for(let j=0;j<L;j++){d&&=fs[j].direct(a.labels[j],b.labels[j],c.labels[j]);let v=fs[j].target(b.labels[j],c.labels[j]);t&&=v===-1||v===a.labels[j]}
    assert(d===t,"prefix verification mismatch");brute+=Number(d);joined+=Number(t)
  }
  const oldSurvivors=final.filter(oldPass);
  return {scope:"Cartesian product of three deterministic unique native-coset samples, z in [-2,2]^r; no infinite exhaustion",N,seed:"0x91e4025b",primes:ps,join_primes:ps.slice(0,L),pairs:visited,triples:N**3,wildcard_pairs:wildPair,stage_counts:counts,axis_coset_counts:arrays.map(A=>Object.fromEntries([...new Set(A.map(x=>x.j))].sort((a,b)=>a-b).map(j=>[j,A.filter(x=>x.j===j).length]))),axis_past_old_height_forms:arrays.map((A,i)=>A.filter(a=>a.height>[700,320,320][i]*1e6).length),prefix_direct_check:{W,brute,joined},best_old_mask_pass_count:topCount,best_prefix:curBest,best,final:final.map(x=>x.map(({j,z,q,v,height,labels})=>({j,z,q,v,height,labels}))),final_passing_old_masks:oldSurvivors.length,input_blobs:Object.fromEntries(Object.entries(files).map(([k,v])=>[k,v.blob]))}
}
// Run search(files,4096), where files maps input basename to {text,blob}.
