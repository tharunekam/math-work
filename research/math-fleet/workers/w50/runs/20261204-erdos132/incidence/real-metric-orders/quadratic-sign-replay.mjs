// Exact arithmetic replay of the ramified imaginary-quadratic sign specialization.
// Parameter (h,t) gives (h²−d t²+2ht√(-d))/(h²+d t²).
// This is a finite regression test of the conventional proof, not a Lean verdict.
function gcd(a,b){a=a<0n?-a:a; b=b<0n?-b:b;while(b){[a,b]=[b,a%b]}return a}
function mod(a,p){return (a%p+p)%p}
function inv(a,p){let m=p,n=mod(a,p),u=0n,v=1n;while(n){const q=m/n;[m,n]=[n,m-q*n];[u,v]=[v,u-q*v]}if(m!==1n)throw Error('singular denominator');return mod(u,p)}
function primeFactors(n){const out=[];for(let j=2;j*j<=n;j++){if(n%j===0){let k=0;while(n%j===0){n/=j;k++}out.push([j,k])}}if(n>1)out.push([n,1]);return out}
function reduce(a,b,c){if(c<0n){a=-a;b=-b;c=-c}const g=gcd(gcd(a,b),c);return [a/g,b/g,c/g]}
function hue(v,p,root){return mod((v[0]+v[1]*root)*inv(v[2],p),p)}
function times(v,w,d){return reduce(v[0]*w[0]-d*v[1]*w[1],v[0]*w[1]+v[1]*w[0],v[2]*w[2])}
function add(v,w){return reduce(v[0]*w[2]+w[0]*v[2],v[1]*w[2]+w[1]*v[2],v[2]*w[2])}
function test(){
 const size=24,maxD=384;
 const result={squarefree_fields:0,field_prime_choices:0,distinct_rotations:0,unit_sign_checks:0,
   additive_checks:0,multiplicative_checks:0,gaussian_rotations:0,positive_odd_prime_images:0,
   negative_odd_prime_images:0,largest_reduced_denominator:0,parameters:{max_squarefree_d:maxD,max_abs_t:size,max_h:size}};
 for(let dNum=1;dNum<=maxD;dNum++){
  const factors=primeFactors(dNum);if(factors.some(p=>p[1]>1))continue;
  const D=BigInt(dNum),m=new Map;
  result.squarefree_fields++;
  for(let h=0;h<=size;h++)for(let t=-size;t<=size;t++){
   if(h===0&&t===0)continue;
   const H=BigInt(h),T=BigInt(t),z=reduce(H*H-D*T*T,2n*H*T,H*H+D*T*T);
   m.set(z.join(','),z);
  }
  const rotations=[...m.values()];result.distinct_rotations+=rotations.length;
  if(dNum===1)result.gaussian_rotations=rotations.length;
  for(const f of (dNum===1?[[2,1]]:factors)){
   const p=BigInt(f[0]),root=dNum===1?1n:0n;result.field_prime_choices++;
   if(mod(root*root+D,p)!==0n||mod(2n*root,p)!==0n)throw Error('bad specialized root');
   for(let j=0;j<rotations.length;j++){
    const z=rotations[j],s=hue(z,p,root);
    if(z[0]*z[0]+D*z[1]*z[1]!==z[2]*z[2]||gcd(gcd(z[0],z[1]),z[2])!==1n)throw Error('bad representation');
    if(s!==1n&&s!==p-1n)throw Error('not a sign');
    result.unit_sign_checks++;
    if(p!==2n){if(s===1n)result.positive_odd_prime_images++;else result.negative_odd_prime_images++}
    result.largest_reduced_denominator=Math.max(result.largest_reduced_denominator,Number(z[2]));
    for(const k of [(j*19+7)%rotations.length,(j*47+11)%rotations.length]){
     const w=rotations[k],u=hue(w,p,root);
     if(hue(add(z,w),p,root)!==mod(s+u,p))throw Error('additive failure');
     result.additive_checks++;
     if(hue(times(z,w,D),p,root)!==mod(s*u,p))throw Error('multiplicative failure');
     result.multiplicative_checks++;
    }
   }
  }
 }
 return result
}
console.log(JSON.stringify(test(),null,2));
