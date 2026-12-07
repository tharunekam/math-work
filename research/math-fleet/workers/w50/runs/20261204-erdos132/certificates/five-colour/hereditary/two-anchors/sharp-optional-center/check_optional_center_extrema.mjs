// Subsets of one angular grid, with the center optional. Distinct chords
// are the positive cyclic differences up to inversion. An observed radius
// equals chord j exactly when the grid order is divisible by six and j=N/6.
export function audit(limit=23,witnessLimit=4096){
 const exact=n=>Math.floor(n/2)-(n%6<=1?1:0);
 let examined=0,withCenter=0,without=0,equality=0,deficits=0,fullDefects=0,deletedDefects=0;
 const minima=Array(limit+2).fill(Infinity);
 for(let t=3;t<=limit;t++){
  const maskAll=2**t-1;
  for(let S=1;S<=maskAll;S+=2){
   let k=0,bits=S;while(bits){bits&=bits-1;k++}
   if(k<4)continue;
   const hist=Array(1+Math.floor(t/2)).fill(0);
   for(let d=1;2*d<=t;d++){
    const rot=((S<<d)&maskAll)|(S>>>(t-d));let b=rot&S,c=0;while(b){b&=b-1;c++}
    hist[d]=c/(d*2===t?2:1);
   }
   for(const center of [0,1]){
    const n=k+center;if(n<5)continue;
    let rare=0;for(let d=1;2*d<=t;d++){
     const edges=hist[d]+(center&&6*d===t?k:0);
     if(edges>0&&edges<=n)rare++;
    }
    if(center&&t%6!==0)rare++;
    if(rare<exact(n))throw Error('counterexample');
    if(rare===exact(n))equality++;
    if(rare<Math.floor(n/2)){
     deficits++;if(!center)throw Error('pure circular deficit');
     let quot=1;for(let j=1;2*j<=t;j++)if(hist[j])quot|=(1<<j)|(1<<(t-j));
     let card=0,bits=quot;while(bits){bits&=bits-1;card++}
     if(card!==2*Math.floor(n/2)||card%6!==0||t%card!==0)throw Error('wrong extremal period');
     let model=0;for(let j=0;j<t;j+=t/card)model|=1<<j;
     if(model!==quot||(S&~model)!==0)throw Error('wrong extremal vertex set');
     if(k===card)fullDefects++;else if(k===card-1)deletedDefects++;else throw Error('wrong number of missing vertices');
    }
    if(center)withCenter++;else without++;
    minima[n]=Math.min(minima[n],rare);examined++;
   }
  }
 }
 const replay=[];
 for(let n=5;n<=witnessLimit;n++){
  const admissibleDeficit=n%6<=1;
  const t=admissibleDeficit?2*Math.floor(n/2):n;
  const deleted=admissibleDeficit&&n%2===0,center=admissibleDeficit;
  const h=t-Number(deleted);
  let rare=0;
  for(let d=1;2*d<=t;d++){
   const diam=2*d===t;
   const full=diam?t/2:t,loss=deleted?(diam?1:2):0,added=center&&6*d===t?h:0;
   let e=full-loss+added;if(e>0&&e<=n)rare++;
  }
  if(rare!==exact(n)||h+Number(center)!==n)throw Error('explicit witness mismatch');
  if(n<=30)replay.push({n,rare});
 }
 return {cyclic_grids_through:limit,anchored_configurations:examined,with_center:withCenter,without_center:without,
 exact_lower_bound_attained:equality,strict_deficit_cases:deficits,full_polygon_deficits:fullDefects,one_deleted_polygon_deficits:deletedDefects,
 observed_minimum_by_size:minima.map((x,n)=>Number.isFinite(x)?[n,x]:null).filter(Boolean),
 explicit_order_witnesses_checked:witnessLimit-4,explicit_orders_through:witnessLimit,first_orders:replay};
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_optional_center_extrema.mjs'))console.log(JSON.stringify(audit(),null,2));
