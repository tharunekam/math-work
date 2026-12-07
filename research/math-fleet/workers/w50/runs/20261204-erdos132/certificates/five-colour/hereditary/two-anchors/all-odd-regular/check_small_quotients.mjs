// Chords in a regular N-gon are indexed by the minimum of the two
// circular step sizes. Quotients are residues modulo N. Bit rotations test
// each oriented step without supplying a subgroup or ambient polygon.
export function check(limit=23){
 let tested=0,dense=0,regular=0,oneHole=0,subgroups=0;
 const byOrder=[];
 for(let n=3;n<=limit;n++){
  const full=2**n-1, bound=2**n;let local=0,hits=0,groups=0,whole=0,deleted=0;
  for(let s=1;s<bound;s+=2){
   let b=s,k=0;while(b){k++;b&=b-1}if(k<2)continue;
   local++;let diff=1,card=1,num=0;
   for(let j=1;j<=n/2;j++){
    const shifted=((s<<j)&full)|(s>>>(n-j));
    if((s&shifted)===0)continue;
    num++;diff|=1<<j;diff|=1<<(n-j);card+=j===n-j?1:2;
   }
   if(2*card<3*k){
    groups++;
    let step=1;while(step<n&&(diff&(1<<step))===0)step++;
    if(n%step!==0||card!==n/step)throw Error('quotient order');
    let holder=0;for(let j=0;j<n;j+=step)holder|=1<<j;
    if(holder!==diff||(s&~holder)!==0)throw Error('missing root');
    if(num!==Math.floor(card/2))throw Error('chord spectrum not full');
   }
   if(4*num+2<3*k){hits++;if(card<k||card>2*num+1||2*card>=3*k)throw Error('wrong bounds')}
   if(k>=4&&k%2===0&&num<=k/2){
    if(card===k)whole++;
    else if(card===k+1)deleted++;
    else throw Error('even extremizer missed');
   }
  }
  tested+=local;dense+=hits;subgroups+=groups;regular+=whole;oneHole+=deleted;
  byOrder.push({order:n,tested:local,dense:hits,subgroup:groups,regular_even_minimizers:whole,one_deleted_even_minimizers:deleted});
 }
 return {max_ambient_order:limit,rooted_subsets:tested,physical_threshold_hits:dense,small_quotient_groups:subgroups,regular_even_minimizers:regular,one_deleted_even_minimizers:oneHole,by_order:byOrder}
}
if(typeof process!=='undefined'&&process.argv[1]?.endsWith('check_small_quotients.mjs'))console.log(JSON.stringify(check(),null,2));
