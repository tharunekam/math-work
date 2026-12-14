// Node.js: node residue-biclique.js > residue-biclique.json
function experiment(){
 const norm=(x,y)=>x*x-x*y+y*y, d=(a,b)=>norm(a[0]-b[0],a[1]-b[1]), gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 const configs=[
  {r2:37,blocks:[[7,13]],period:[7,13,19]},
  {r2:91,blocks:[[7,13]],period:[7,13,19]},
  {r2:169,blocks:[[7,13]],period:[7,13,19,31]},
  {r2:91,blocks:[[7,13,19]],period:[7,13,19,31]},
  {r2:169,blocks:[[7,13],[19,31]],period:[7,13,19,31]},
  {r2:289,blocks:[[7,13],[19,31]],period:[7,13,19,31]},
  {r2:441,blocks:[[7,13],[19,31]],period:[7,13,19,31]},
  {r2:289,blocks:[[7,13],[31,37]],period:[7,13,31,37]},
  {r2:441,blocks:[[7,13],[61,67]],period:[7,13,61,67]},
  {r2:441,blocks:[[7,13,19],[31,37,43]],period:[7,13,19,31,37,43]}
 ];
 let total=0,results=[],scopes=[];
 function run(c,ci){
  let W=[], R=Math.ceil(Math.sqrt(4*c.r2/3));
  for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(norm(x,y)>1&&norm(x,y)<=c.r2)W.push([x,y]);
  let N=W.length, P=c.period.reduce((a,b)=>a*b,1);if(4*c.r2>=P)throw Error("subperiod injectivity not guaranteed");
  let L=new Int32Array(N*N),G=new Uint8Array(N*N),labels=new Set(),M=0;
  for(let i=0;i<N;i++)for(let j=0;j<i;j++){let l=d(W[i],W[j]);L[i*N+j]=L[j*N+i]=l;if(c.blocks.every(B=>B.some(p=>l%p===0))){G[i*N+j]=G[j*N+i]=1;M++;labels.add(l)}}
  const ns=[4,6,8,12,16,24,32,48,64].filter(n=>n*2<=N);
  function core(n,advanced){
   let H=G.slice(),rounds=0,removed=0,edges=M,degreeRemoved=0,supportRemoved=0;
   while(edges>0){
    let adj=Array.from({length:N},()=>[]);for(let i=0;i<N;i++)for(let j=0;j<i;j++)if(H[i*N+j]){adj[i].push(j);adj[j].push(i)}
    let rm=[];
    for(let i=0;i<N;i++)for(let j of adj[i])if(j<i&&(adj[i].length<n||adj[j].length<n))rm.push([i,j]);
    if(rm.length){degreeRemoved+=rm.length}
    else if(advanced){
      let C=new Uint16Array(N*N);
      for(let a=0;a<N;a++){let v=adj[a];for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){let u=v[i],w=v[j];C[u*N+w]++;C[w*N+u]++}}
      for(let i=0;i<N;i++)for(let j of adj[i])if(j<i){
       let a=0,b=0;for(let k of adj[j])if(k!==i&&C[i*N+k]>=n)a++;for(let k of adj[i])if(k!==j&&C[j*N+k]>=n)b++;
       if(a<n-1||b<n-1)rm.push([i,j]);
      }
      supportRemoved+=rm.length;
    }
    if(!rm.length)break;
    for(let [i,j]of rm)H[i*N+j]=H[j*N+i]=0;
    edges-=rm.length;removed+=rm.length;rounds++;
   }
   return {H,edges,rounds,removed,degreeRemoved,supportRemoved};
  }
  // For large graphs only run the sparse divisor-cover scopes; all targets checked.
  for(let n of ns){
   if(n*n>M){scopes.push({ci,n,ambient:N,edges:M,countReject:true,degreeEdges:0,advancedEdges:0});continue}
   let a=core(n,false),z=a.edges?core(n,true):a;
   scopes.push({ci,n,ambient:N,edges:M,countReject:false,degreeEdges:a.edges,advancedEdges:z.edges,rounds:z.rounds,supportRemoved:z.supportRemoved});
   if(!z.edges)continue;
   // Greedy biclique with exact common-neighbor sets. No prescribed residue orientation.
   let H=z.H,adj=Array.from({length:N},()=>[]);for(let i=0;i<N;i++)for(let j=0;j<N;j++)if(H[i*N+j])adj[i].push(j);
   let eligible=[...W.keys()].filter(i=>adj[i].length>=n).sort((a,b)=>adj[b].length-adj[a].length||a-b);
   let best=null,primitive=null,attempts=0,successes=0,primitiveSuccesses=0;
   let rng=(32174+ci*1009+n*17)>>>0;function random(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng/4294967296}
   const tries=Math.min(eligible.length,28);
   for(let t=0;t<tries;t++){
    let a0=t<14?eligible[t]:eligible[Math.floor(random()*eligible.length)];
    if(a0===undefined)continue;let A=[a0],C=adj[a0].slice(),used=new Uint8Array(N);used[a0]=1;
    while(A.length<n){
      let cand=[];
      for(let i of eligible)if(!used[i]){
        let k=0;for(let j of C)k+=H[i*N+j];if(k>=n)cand.push([i,k]);
      }
      if(!cand.length)break;
      cand.sort((a,b)=>b[1]-a[1]||a[0]-b[0]);
      let i=cand[t%3===0?0:Math.floor(random()*Math.min(4,cand.length))][0];used[i]=1;A.push(i);C=C.filter(j=>H[i*N+j]);
    }
    attempts++;if(A.length!==n||C.length<n)continue;
    // Greedy B selection: prefer new labels count, tie by radial compactness.
    let B=[],pal=new Set();
    while(B.length<n){
     let choice=-1,bestCost=Infinity;
     for(let j of C)if(!B.includes(j)){let S=new Set(A.map(i=>L[i*N+j]).filter(l=>!pal.has(l)));let cost=S.size*100000+norm(...W[j]);if(cost<bestCost){bestCost=cost;choice=j}}
     B.push(choice);for(let i of A)pal.add(L[i*N+choice]);
    }
    let palette=[...pal].sort((a,b)=>a-b),g=palette.reduce(gcd,0);successes++;
    let row={A:A.map(i=>W[i]),B:B.map(i=>W[i]),palette,K:palette.length,gcd:g};
    if(!best||row.K<best.K)best=row;
    if(g===1){primitiveSuccesses++;if(!primitive||row.K<primitive.K)primitive=row}
   }
   if(best){
    let row={ci,n,ambient:N,period:P,blocks:c.blocks,r2:c.r2,allowed_actual_labels:labels.size,attempts,successes,primitiveSuccesses,best,primitive};results.push(row);
    total+=n*n*(1+Number(!!primitive));
   }
  }
  return {ci,...c,N,P,actual_allowed_edges:M,actual_allowed_labels:[...labels].sort((a,b)=>a-b)};
 }
 const ambient=configs.map(run);
 return {ambient,scopes,results,selected_complete_edges:total};
}
console.log(JSON.stringify(experiment(),null,2));
