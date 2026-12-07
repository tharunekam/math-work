// Exact independent finite benchmarks for exceptional triples and third-grade cells.
function test(){
 const out={triple_banks:0,triple_sharp:0,ordinary_singleton_banks:0,three_child_vectors:0,
  positive_two_color_populations:[],positive_three_color_populations:[],largest_cell:0};
 for(const p of [2,3,5,7,11]) for(let mask=1;mask<(1<<p);mask++){
  let n=0;for(let i=0;i<p;i++)n+=mask>>i&1;
  for(let delta=1;delta<=Math.max(1,Math.floor((p-1)/2));delta++){
   let edges=0;const deg=Array(p).fill(0);
   for(let i=0;i<p;i++)if(mask>>i&1)for(let j=i+1;j<p;j++)if(mask>>j&1){
    if((j-i)%p===delta||(i-j+p)%p===delta){edges++;deg[i]++;deg[j]++}
   }
   if(edges>n||Math.max(...deg)>2)throw Error('singleton capacity');
   out.ordinary_singleton_banks++;
   for(let i=0;i<p;i++)if(mask>>i&1){
    const tripleEdges=edges+2*deg[i],sites=n+2;
    if(tripleEdges>sites+2)throw Error('triple capacity');
    out.triple_banks++;if(tripleEdges===sites+2)out.triple_sharp++;
   }
  }
 }
 for(let x=0;x<=4;x++)for(let y=0;y<=4;y++)for(let z=0;z<=4;z++){
  const s=x+y+z,e=x*y+x*z+y*z;out.three_child_vectors++;
  out.largest_cell=Math.max(out.largest_cell,s);
  if(3*e>s*s||e>4*s)throw Error('tripartite budget');
  for(let k=2;k<=3;k++)if(k*s<e){
   if(3*k>=s)throw Error('rich population');
   const populations=k===2?out.positive_two_color_populations:out.positive_three_color_populations;
   if(!populations.includes(s))populations.push(s);
  }
 }
 out.positive_two_color_populations.sort((a,b)=>a-b);out.positive_three_color_populations.sort((a,b)=>a-b);
 return out
}
console.log(JSON.stringify(test(),null,2));
