// Verify angular multiplicity lower bounds on integer coordinates. Each
// pair quotient is encoded by the real and imaginary numerators of u/v
// with the common positive denominator R equal to the squared radius.
export function check(limit=65){
 let subsets=0,ambient=0,directed=0,strict=0,singleton=0,improved=0,heavier=0;
 const radii=[];
 for(let R=1;R<=limit;R++){
  const sites=[];
  for(let x=-Math.floor(Math.sqrt(R));x<=Math.floor(Math.sqrt(R));x++)
   for(let y=-Math.floor(Math.sqrt(R));y<=Math.floor(Math.sqrt(R));y++)if(x*x+y*y===R)sites.push([x,y]);
  if(sites.length<4||sites.length>16)continue;
  let atR=0;const n=sites.length;
  for(let mask=1;mask<2**n;mask+=2){
   const B=sites.filter((_,i)=>mask&(1<<i));if(B.length<2)continue;
   subsets++;atR++;const dirs=new Map(),freq=new Map();
   for(const [x,y] of B)for(const [u,v] of B){
    const a=x*u+y*v,b=y*u-x*v,key=a+','+b;
    let t=dirs.get(key);if(!t){t={a,b,k:0};dirs.set(key,t)}t.k++;
   }
   for(let i=0;i<B.length;i++)for(let j=0;j<i;j++){
    const d=(B[i][0]-B[j][0])**2+(B[i][1]-B[j][1])**2;
    freq.set(d,(freq.get(d)||0)+1);
   }
   for(const {a,b,k} of dirs.values())if(b!==0){
    directed++;if(freq.get(2*(R-a))!==k)throw Error('wrong directed-to-unordered count');
    if(k<2*B.length-dirs.size)throw Error('quotient intersection lower bound');
   }
   for(const extras of [[],[[10,13]],[[10,13],[-12,11]],[[0,0]]]){
    const A=B.concat(extras),f=new Map(freq);ambient++;
    for(let i=B.length;i<A.length;i++)for(let j=0;j<i;j++){
     const d=(A[i][0]-A[j][0])**2+(A[i][1]-A[j][1])**2;f.set(d,(f.get(d)||0)+1);
    }
    for(const {a,b,k} of dirs.values())if(b!==0){
     const nPairs=f.get(2*(R-a));if(nPairs<k)throw Error('ambient bound');
     if(nPairs>k)strict++;
    }
    if(dirs.size+2<=2*B.length){
     heavier++;
     if([...f.values()].some(v=>v===1)){
      singleton++;if(dirs.size>2*f.size)throw Error('singleton sharpening');
      if(dirs.size===2*f.size)improved++;
     }
    }
   }
  }
  radii.push({squared_radius:R,original_circle:n,anchored_subsets:atR});
 }
 return {max_squared_radius:limit,integer_circles:radii.length,rooted_circle_subsets:subsets,
  genuine_ambient_configurations:ambient,non_self_inverse_directions_checked:directed,
  strict_ambient_multiplicity_bounds:strict,heavy_ambient_cases:heavier,
  heavy_singleton_cases:singleton,sharp_singleton_cases:improved,radii};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_angular_multiplicity.mjs'))console.log(JSON.stringify(check(),null,2));
