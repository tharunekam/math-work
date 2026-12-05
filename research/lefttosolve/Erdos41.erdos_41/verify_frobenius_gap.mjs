// Exhaustive small-field checks of the orbit lemma and the sharp old example.
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
function circularSpan(values,m) {
  const v=[...new Set(values)].sort((a,b)=>a-b);
  let largest=v[0]+m-v[v.length-1];
  for(let i=1;i<v.length;i++)largest=Math.max(largest,v[i]-v[i-1]);
  return m-largest;
}
const old=[0,1,7,176,49,74,206],mod=342,q=7;
let minimum=mod,unitPairChecks=0;
for(let u=1;u<mod;u++)if(gcd(u,mod)===1) {
  for(let s=0;s<7;s++)for(let t=0;t<s;t++) {
    const ids=[s,t,2*s%7,2*t%7];
    const width=circularSpan(ids.map(i=>u*old[i]%mod),mod);
    if(width<q)throw Error('Frobenius quadruple in short arc');
    minimum=Math.min(minimum,width);unitPairChecks++;
  }
}
const fields=[];
for(const q of [7,13,19]){
  let lambda=2;while(lambda*lambda*lambda%q!==1)lambda++;
  let maximum=0;
  for(let mask=0;mask<2**q;mask++){
    let count=0,intersection=0;
    for(let i=0;i<q;i++){
      if(!(mask&(1<<i)))continue;
      count++;
      if(mask&(1<<(lambda*i%q)))intersection++;
    }
    if(intersection<=1)maximum=Math.max(maximum,count);
  }
  if(maximum!==(q+2)/3)throw Error('incorrect orbit maximum');
  fields.push({q,lambda,checked_subsets:2**q,max_size_with_intersection_at_most_one:maximum});
}
console.log(JSON.stringify({old_affine_unit_parameter_pair_checks:unitPairChecks,
  old_example_least_circular_diameter:minimum,fields},null,2));
