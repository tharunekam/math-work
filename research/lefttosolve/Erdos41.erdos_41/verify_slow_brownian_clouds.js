// Run with node verify_slow_brownian_clouds.js. Check the discrete carry inputs for all fillings.
"use strict";
const a=[0,4,7,27,32,93,137,212,355,500,667,864];
const cuts=[2,5,10], widths=[2,3,5,3];
function expanded(x){
 let y=0n,src=0, dst=0;
 for(let t=0;t<widths.length;t++){
  const w=widths[t];y|=(BigInt(x>>src)&((1n<<BigInt(w))-1n))<<BigInt(dst);
  src+=w;dst+=w+(t<cuts.length?5:0);
 }
 return y;
}
const tagBits=cuts.map((v,j)=>1n<<BigInt(v+5*j+2));
const clouds=a.map((x,i)=>{
 const active= i<2 ? 0:i<5?1:i<9?2:3;
 const ys=[];
 for(let m=0;m<(1<<active);m++){
  let value=expanded(x);
  for(let b=0;b<active;b++)if(m&(1<<b))value+=tagBits[b];
  ys.push(value);
 }
 return ys;
});
const singles=new Map(),doubles=new Map();
for(let i=0;i<a.length;i++){
 for(const y of clouds[i]){if(singles.has(y))throw Error("single collision");singles.set(y,i);}
 for(const y of clouds[i])for(const z of clouds[i]){
  const s=y+z;if(doubles.has(s)&&doubles.get(s)!==i)throw Error("crossed doubled clouds");doubles.set(s,i);
 }
}
const sites=[...singles],triples=new Map();let tested=0;
for(let i=0;i<sites.length;i++)for(let j=i;j<sites.length;j++)for(let k=j;k<sites.length;k++){
 const s=sites[i][0]+sites[j][0]+sites[k][0], ids=[sites[i][1],sites[j][1],sites[k][1]].sort((a,b)=>a-b).join(",");
 if(triples.has(s)&&triples.get(s)!==ids)throw Error("three-site payload ambiguity");triples.set(s,ids);tested++;
}
console.log(JSON.stringify({old_sites:a.length,possible_sites:sites.length,double_cloud_union:doubles.size,three_word_sums_tested:tested,three_word_values:triples.size}));
