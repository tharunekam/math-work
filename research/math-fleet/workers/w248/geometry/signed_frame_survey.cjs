function checkSignedFrames(p) {
  if(!Number.isInteger(p)||p<3||p>53||Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(k=>p%k===0))throw Error("odd prime ≤53 required");
  const mod=x=>(x%p+p)%p,key=(a,b,c,d)=>((a*p+b)*p+c)*p+d;
  const gs=[],idx=new Int32Array(p**4);
  for(let a=0;a<p;a++)for(let b=0;b<p;b++)for(let c=0;c<p;c++)for(let d=0;d<p;d++)if(mod(a*d-b*c)===1){idx[key(a,b,c,d)]=gs.length+1;gs.push([a,b,c,d]);}
  const id=(a,b,c,d)=>idx[key(mod(a),mod(b),mod(c),mod(d))]-1;
  function mul(g,h){const [a,b,c,d]=gs[g],[e,f,i,j]=gs[h];return id(a*e+b*i,a*f+b*j,c*e+d*i,c*f+d*j);}
  const one=id(1,0,0,1),minus=id(-1,0,0,-1),letters=[id(0,-1,1,0),id(0,1,-1,0),id(1,1,0,1),id(1,-1,0,1)];
  const T=[];const sq=new Set(Array.from({length:p},(_,k)=>k*k%p));let nonsquare=2;while(sq.has(nonsquare))nonsquare++;
  if(p%4===3){for(let a=1;a<p;a++)for(let d=1;d<p;d++)if(a*d%p===1)T.push(id(a,0,0,d));}
  else {for(let a=0;a<p;a++)for(let b=0;b<p;b++)if(mod(a*a-nonsquare*b*b)===1)T.push(id(a,nonsquare*b,b,a));}
  const H=[...new Set(T.map(g=>mul(g,g)))];if(H.length*2!==T.length||H.length%2!==1||H.includes(minus))throw Error("torus sign");
  const reps=[],coset=new Int32Array(gs.length);coset.fill(-1);
  for(let g=0;g<gs.length;g++){if(coset[g]>=0)continue;const t=reps.length;reps.push(g);for(let h of H){const z=mul(g,h);if(coset[z]>=0)throw Error("overlap");coset[z]=t;}}
  const adj=gs.map(g=>[]);for(let g=0;g<gs.length;g++)for(let h of letters)adj[g].push(mul(h,g));
  const cadj=reps.map(g=>letters.map(h=>coset[mul(h,g)]));
  function bfs(graph,x){let dist=new Uint8Array(graph.length);dist.fill(255);const queue=new Uint32Array(graph.length);dist[x]=0;queue[0]=x;let tail=1;for(let head=0;head<tail;head++){let g=queue[head];for(let h of graph[g])if(dist[h]===255){dist[h]=dist[g]+1;queue[tail++]=h;}}if(tail!==graph.length)throw Error("incomplete");return dist;}
  const full=bfs(adj,one),layers=[];for(let z of full)layers[z]=(layers[z]??0)+1;
  let cum=0,r=-1;for(let d=0;d<layers.length;d++){cum+=layers[d];if(4*cum<reps.length)r=d;else break;}
  const maxDistance=new Uint8Array(gs.length),fix=new Uint32Array(gs.length),trail=[];
  const perm=reps.map((_,i)=>i);let seed=391239+p;for(let i=perm.length-1;i>0;i--){seed=(Math.imul(seed,1664525)+1013904223)>>>0;const j=seed%(i+1);[perm[i],perm[j]]=[perm[j],perm[i]];}
  let first=0;for(let i=0;i<perm.length;i++){const x=perm[i],start=reps[x],depth=bfs(cadj,x);let miss=0;
    for(let g=0;g<gs.length;g++){const y=coset[mul(g,start)];if(y===x)fix[g]++;if(depth[y]>full[g])throw Error("projection distance");if(depth[y]>maxDistance[g])maxDistance[g]=depth[y];if(Math.min(r+1,maxDistance[g])!==Math.min(r+1,full[g]))miss++;}
    if(i<16)trail.push(miss);if(!first&&!miss)first=i+1;
  }
  const fixHist={};for(let g=0;g<gs.length;g++)if(g!==one){if(fix[g]>4)throw Error("fixed bound");fixHist[fix[g]]=(fixHist[fix[g]]??0)+1;}
  if(fix[minus]!==0||!first)throw Error("signed recovery failed");
  const confusions={};for(let g=0;g<gs.length;g++)if(maxDistance[g]!==full[g]){const k=full[g]+":"+maxDistance[g];confusions[k]=(confusions[k]??0)+1;}
  return {prime:p,group_order:gs.length,state_count:reps.length,torus:p%4===3?"split":"nonsplit",torus_size:T.length,H_size:H.length,nonidentity_fixed_counts:fixHist,minus_identity_fixed_count:fix[minus],largest_radius_with_4Ball_less_than_states:r,number_of_states_needed_in_example_order:first,initial_number_of_incorrect_truncations:trail,original_layers:layers,complete_all_state_distance_discrepancy:confusions};
}

if (require.main === module) {
  const primes = process.argv.slice(2).map(Number);
  if (!primes.length) throw new Error("provide at least one odd prime");
  process.stdout.write(JSON.stringify(primes.map(checkSignedFrames))+"\n");
}
module.exports = {checkSignedFrames};
