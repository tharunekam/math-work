// Exact continuant collision moduli in the rescaled trace annulus.
// Run with Node.js. All matrix coordinates, traces and physical moduli are BigInts.
function mul(a,b) {
  return [a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],
          a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]];
}
function trace(a) {return a[0]+a[3];}
function det(a) {return a[0]*a[3]-a[1]*a[2];}
function run(j,m) {
  const id=[1n,0n,0n,1n],A=[3n,1n,1n,0n],powers=[id];
  for(let i=0;i<2*j;i++) powers.push(mul(powers.at(-1),A));
  const level=trace(powers[2*j]),levels=new Set,tracePairs=new Map;
  let words=0, maxMultiplicity=0,minimumExponent=2*j,maximumExponent=0;
  let min=null,max=null,matches=0;
  function visit(remaining,M) {
    if(remaining>0) {
      for(let a=1;a+1<=remaining;a++)visit(remaining-a-1,mul(M,[BigInt(a),1n,1n,0n]));
      return;
    }
    words++;
    const T=trace(M),U=trace(mul(A,M)),e=det(M);
    const z=M[1]-M[2],v=13n*M[0]-3n*U-2n*T;
    if(v*v-13n*z*z!==4n*(-U*U+3n*U*T+T*T-13n*e)) throw Error('Pell equation');
    const key=[T,U,e].join(',');const count=(tracePairs.get(key)??0)+1;
    tracePairs.set(key,count); maxMultiplicity=Math.max(maxMultiplicity,count);
    let lo=0,hi=2*j;
    while(lo<hi){const mid=(lo+hi)>>1;if(trace(mul(powers[mid],M))>=level)hi=mid;else lo=mid+1;}
    const W=mul(powers[lo],M),n=trace(W),sq=mul(W,W),d=det(W);
    if(n<level||n>=4n*level||![-1n,1n].includes(d))throw Error('annulus');
    if((sq[0]+d)%n||sq[1]%n||sq[2]%n||(sq[3]+d)%n)throw Error('physical scalar square');
    if(lo&&trace(mul(powers[lo-1],M))>=level)throw Error('first exponent');
    if(4*lo+m>8*j+m)throw Error('length');
    minimumExponent=Math.min(minimumExponent,lo);maximumExponent=Math.max(maximumExponent,lo);
    if(min===null||n<min)min=n;if(max===null||n>max)max=n;
    levels.add(n.toString());matches++;
  }
  visit(m,id);
  return {j,m,L_j:String(level),words,distinct_trace_pairs:tracePairs.size,
          largest_trace_pair_multiplicity:maxMultiplicity,distinct_physical_moduli:levels.size,
          min_modulus:String(min),max_modulus:String(max),range_of_exponents:[minimumExponent,maximumExponent],
          independently_verified_scalar_squares:matches,original_ball_radius_bound:8*j+m};
}
const results=[[12,12],[20,16],[30,20],[40,24]].map(args=>run(...args));
console.log(JSON.stringify(results,null,2));
