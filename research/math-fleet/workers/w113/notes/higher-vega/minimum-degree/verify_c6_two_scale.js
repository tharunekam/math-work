'use strict';
function verify(){
  const E=[[0,1],[2,3],[0,4],[2,4],[0,5],[3,5],[1,6],[2,6],[1,7],[3,7]];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)E.push([8+i,11+j]);
  E.push([0,12],[0,13],[1,9],[1,10],[2,9],[2,12],[3,10],[3,13]);
  for(let i=4;i<8;i++)E.push([i,8],[i,11]);
  const w=[2,2,2,2,1,1,1,1,1,1,1,1,1,1], labels=w.flatMap((n,i)=>Array(n).fill(i));
  const adj=(x,y)=>E.some(([a,b])=>a===x&&b===y||b===x&&a===y);
  const N=labels.map(x=>labels.reduce((m,y,j)=>m|(adj(x,y)?1<<j:0),0)),landmarks=labels.map((g,i)=>g>=8?i:-1).filter(x=>x>=0);
  const pop=new Uint8Array(1<<18),energy=new Uint8Array(1<<18),hist={};
  for(let m=1;m<pop.length;m++){let prev=m&(m-1),i=31-Math.clz32(m^prev);
    pop[m]=1+pop[prev];energy[m]=energy[prev]+pop[prev&N[i]];
    if(pop[m]===9)hist[energy[m]]=(hist[energy[m]]??0)+1;
  }
  const max_ind_ep=Object.entries(Array.from(energy).reduce((q,e,m)=>{if(e===0)q[pop[m]]=(q[pop[m]]??0)+1;return q;},{})).sort((a,b)=>Number(b[0])-Number(a[0]))[0];
  if(String(max_ind_ep)!=='6,20')throw Error('independence');
  const myc=[2,3,13,8,12,10,9,7,0,6,1],colors=[0,1,0,1,1,2,2,2,0,2,2,0,1,3];
  if(E.some(([a,b])=>colors[a]===colors[b]))throw Error('four-coloring');
  for(let i=0;i<11;i++)for(let j=i+1;j<11;j++){
     const says=j===10?i>=5:(i<5&&((j-i)%5===1||(j-i)%5===4));
     if(adj(myc[i],myc[j])!==says)throw Error('Mycielski pair '+[i,j]);
  }
  const degrees=N.map(q=>pop[q]), lm=landmarks.reduce((m,i)=>m|(1<<i),0);
  for(let i=0;i<14;i++)for(let j=0;j<i;j++)if(!adj(i,j)&&!w.some((_,k)=>adj(i,k)&&adj(j,k)))throw Error('maximality');
  if(!degrees.every(d=>d===6)||!N.every(q=>pop[q&lm]===2))throw Error('degree/landmarks');
  let triangles=0;for(let i=0;i<18;i++)for(let j=0;j<i;j++)if(N[i]>>j&1)for(let k=0;k<j;k++)if((N[i]>>k)&(N[j]>>k)&1)triangles++;
  if(triangles||Math.min(...Object.keys(hist).map(Number))!==6||hist[6]!==40)throw Error('original extremum');
  let small=[];
  for(let n=3;n<=32;n+=3){
    for(let ti=1;6*ti<=n;ti++)for(let a=1;a<=n;a++)for(let b=a;b<=n;b++){
      let J=a+b,s=ti+J;
      if(4*s>n||2*ti<n/3-J+2||75*J>=7*n||375*J<=11*n)continue;
      small.push([n,ti,a,b]);}
  }
  if(JSON.stringify(small)!==JSON.stringify([[24,4,1,1],[30,5,1,1]]))throw Error('size inventory '+JSON.stringify(small));
  return {quotient_edges:E,weights_at_sharpness:w,physical_degrees:degrees,physical_landmarks:landmarks, independence_number:6,maximum_independent_sets:20,fractional_chromatic_number:3,chromatic_number:4,induced_Mycielski_C5:myc,four_coloring:colors,
    triangle_count:triangles,maximal_triangle_free:true,every_vertex_meets_exactly_two_landmarks:true,ordinary_halves:Object.values(hist).reduce((a,b)=>a+b),
    ordinary_minimum:6,minimizing_halves:hist[6],all_nine_subset_edge_counts:hist,
    original_normalized_minimum:'1/54',uncovered_by_simple_mass_test_below_33:small};
}
console.log(JSON.stringify(verify(), null, 2));
