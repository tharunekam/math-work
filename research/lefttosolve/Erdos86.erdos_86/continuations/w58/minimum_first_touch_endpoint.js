'use strict';
function replay(){
 const stats={schema:1,graphs:{},endpoint_orders:0,matching_cover_checks:0,positive_minimum:0,hybrid_checks:0,trajectories:0,neutral_trajectories:0,global_neutral:0,positive_recycling:0,positive_global_recycling:0,trajectory_checks:0,positive_first_touch:0,strict_cover_savings:0,cardinality_checks:0,variation_checks:0};
 const pop=x=>{let c=0;while(x){x&=x-1;c++}return c},assert=(a,msg)=>{if(!a)throw Error(msg)},sz=g=>g.reduce((s,x)=>s+pop(x),0);
 const orders=a=>a.length===0?[[]]:a.flatMap(x=>orders(a.filter(y=>y!==x)).map(t=>[x,...t]));
 let seed=0x58aa701;const rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let n=2;n<=4;n++){
  const K=1<<(n-1),V=1<<n,FULL=(1<<K)-1,E=n*K,M=[0,1,3,9,24][n],L=M-2*[0,1,3,9,24][n-1],A=M-n*L;
  const axis=Array.from({length:n},(_,i)=>i),site=(i,x)=>(x&((1<<i)-1))|((x>>(i+1))<<i),bit=(i,x)=>1<<site(i,x),fs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let x=0;x<V;x++)if(!(x&((1<<i)|(1<<j))))fs.push([i,j,bit(i,x),bit(i,x^(1<<j)),bit(j,x),bit(j,x^(1<<i))]);
  const has=(g,i,a,b)=>(g[i]&(a|b))===(a|b),valid=g=>fs.every(([i,j,a,b,c,d])=>!(has(g,i,a,b)&&has(g,j,c,d)));
  const graphs=[];
  if(n<=3){for(let x=0;x<(1<<E);x++){let g=axis.map(i=>(x>>(i*K))&FULL);if(valid(g))graphs.push(g)}assert(Math.max(...graphs.map(sz))===M,"max")}
  else{
   function match(unseen,g){if(!unseen){if(valid(g))graphs.push(g.slice());return}let x=31-Math.clz32(unseen&-unseen);for(let i of axis){let y=x^(1<<i);if(unseen&(1<<y)){let b=bit(i,x);g[i]^=b;match(unseen^(1<<x)^(1<<y),g);g[i]^=b}}}
   match((1<<V)-1,axis.map(()=>FULL));assert(graphs.length===8&&graphs.every(g=>sz(g)===M),"Q4 exact maxima");
   for(let z=0;z<24;z++){let g=axis.map(()=>0),es=axis.flatMap(i=>Array.from({length:K},(_,k)=>[i,1<<k]));for(let k=es.length-1;k>0;k--){let j=rand()%(k+1);[es[j],es[k]]=[es[k],es[j]]}for(let [i,b] of es){if(rand()%5===0)continue;g[i]|=b;if(!valid(g))g[i]^=b}if(!graphs.some(h=>h.every((v,i)=>v===g[i])))graphs.push(g)}
  }
  stats.graphs[n]=graphs.length;
  const ords=orders(axis);
  function minimum(G,B,O){
   let pos=axis.map(i=>O.indexOf(i)),pairs=axis.map(()=>[]);
   for(let [i,j,a,b,c,d] of fs){if(pos[i]<pos[j]){if(has(B,i,a,b)&&has(G,j,c,d))pairs[j].push([c,d]);}else if(has(B,j,c,d)&&has(G,i,a,b))pairs[i].push([a,b]);}
   let C=axis.map(j=>{
    let best=G[j],k=pop(best);for(let s=G[j];;s=(s-1)&G[j]){let z=pop(s);if(z<k&&pairs[j].every(([a,b])=>s&(a|b))){best=s;k=z}if(s===0)break}
    let adj=Array.from({length:K},()=>[]);for(let [a,b] of pairs[j]){let x=31-Math.clz32(a),y=31-Math.clz32(b);if(pop(x)%2===1)[x,y]=[y,x];assert(pop(x)%2===0&&pop(y)%2===1,"bipartite");adj[x].push(y)}
    let m=Array(K).fill(-1),nu=0;function aug(x,seen){for(let y of adj[x]){if(seen[y])continue;seen[y]=true;if(m[y]<0||aug(m[y],seen)){m[y]=x;return true}}return false}
    for(let x=0;x<K;x++)if(pop(x)%2===0&&aug(x,Array(K).fill(false)))nu++;
    assert(nu===k&&pairs[j].every(([a,b])=>best&(a|b)),"cover matching");stats.matching_cover_checks++;return best;
   });
   let H=G.map((x,i)=>x&~C[i]),hs=[H.slice()],cost=sz(C);assert(valid(H),"pruned initial");
   for(let i of O){H=H.slice();H[i]=B[i];assert(valid(H),"minimum hybrid");hs.push(H)}assert(H.every((v,i)=>v===B[i]),"endpoint");
   stats.endpoint_orders++;stats.hybrid_checks+=hs.length;if(cost)stats.positive_minimum++;return {C,cost,hs,pairs};
  }
  function step(G,i,T,choice){let H=G.slice();H[i]=T;for(let [a,b,u,v,w,z] of fs)if(a===i||b===i){if(has(H,a,u,v)&&has(H,b,w,z)){let j=a===i?b:a;let bits=a===i?[w,z]:[u,v];H[j]&=~bits[choice%2]}}assert(valid(H),"literal step");return H}
  function trajectory(G,O,neutral){
   let gs=[G.slice()];for(let i of O){let H=gs[gs.length-1],best;if(neutral){let bestD=-1;for(let T=0;T<=FULL;T++){let R=step(H,i,T,0);if(sz(R)!==sz(H))continue;let d=axis.reduce((s,j)=>s+(j===i?0:pop(H[j]&~R[j])),0);if(d>bestD){best=R;bestD=d}}assert(best!==undefined,"neutral exists");}else best=step(H,i,rand()&FULL,rand());
    gs.push(best);
   }
   const B=gs[n],pre=axis.map(j=>gs[O.indexOf(j)][j]),first=G.reduce((s,x,j)=>s+pop(x&~pre[j]),0),def=M-Math.min(...gs.map(sz));let rec=0;
   for(let t=0;t<n;t++)for(let j of axis)if(O.indexOf(j)<t)rec+=pop(gs[t][j]&~gs[t+1][j]);
   const opt=minimum(G,B,O);assert(opt.cost<=first,"minimum first touch");for(let j of axis)assert(opt.pairs[j].every(([a,b])=>(G[j]&~pre[j])&(a|b)),"physical first touch covers");if(first)stats.positive_first_touch++;if(opt.cost<first)stats.strict_cover_savings++;
   let prev=null,down=0,up=0;for(let t=0;t<=n;t++){
    let H=axis.map(j=>O.indexOf(j)<t?B[j]:pre[j]);assert(valid(H)&&H.every((v,j)=>(v&~gs[t][j])===0),"literal compression subset");
    assert(sz(opt.hs[t])>=sz(H)&&sz(H)>=M-A-n*def&&sz(H)<=M,"cardinality dominance");
    assert(sz(gs[t])-sz(H)===axis.reduce((s,j)=>s+pop(gs[t][j]&~H[j]),0),"exact deletion difference");
    if(prev){let d=sz(opt.hs[t])-sz(prev);down+=Math.max(0,-d);up+=Math.max(0,d)}
    prev=opt.hs[t];stats.cardinality_checks++;stats.trajectory_checks++;
   }
   assert(first<=A+n*def&&down<=A+n*def&&up<=A+n*def,"variation bounds");stats.variation_checks++;
   stats.trajectories++;if(neutral)stats.neutral_trajectories++;if(rec)stats.positive_recycling++;if(neutral&&sz(G)===M){stats.global_neutral++;if(rec)stats.positive_global_recycling++}
  }
  for(let q=0;q<graphs.length;q++){let G=graphs[q];for(let O of ords){
   if(n<4||q<8||O===ords[0]){minimum(G,graphs[rand()%graphs.length],O);trajectory(G,O,false);trajectory(G,O,true)}
  }}
  if(n===4)for(let G of graphs.slice(0,8))for(let B of graphs.slice(0,8))for(let O of ords)minimum(G,B,O);
 }
 return stats;
}
console.log(JSON.stringify(replay()));
