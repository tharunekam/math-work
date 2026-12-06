'use strict';

// Integer square and complete periodic quadratic-residue filters on the resonant Pell family.
// All elliptic coefficients, four marked inputs, and integer square tests use BigInt.


function resonantModels(maxH,maxT){
 const rows=[];for(let h=3;h<=maxH;h+=2){const m=h*h,b=(m-1)/2,g=h*(m-1),j=-(h+1)/2;for(let T=2;T<=maxT;T++){
   const n=T*T-1;if(n%m)continue;const A=n/m;if((A-4)%m)continue;
   const E=(b*b*A-1)/m;if(!Number.isSafeInteger(E)||E<=A)throw Error('coefficient bound');
   rows.push({m,T,g,A,E,j});
 }}return rows;
}

function scanExtraMarks(candidates, maximumX) {
  const primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127];
  const mod=(v,p)=>(v%p+p)%p;
  function gcd(a,b){while(b){const r=a%b;a=b;b=r}return a<0n?-a:a}
  function squareRoot(n) {
    if (n<0n) return null;
    if(n<2n)return n;
    let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));
    while(true){const b=(a+n/a)/2n;if(b>=a)return a*a===n?a:null;a=b}
  }
  const models=[];
  for(const row of candidates){
    const {m,T,g,A,E,j}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
    const a=g*A,b=g*E,N=1n+2n*m*E;
    let P=1n,Q=1n;
    const sign=j<0n?-1n:1n;
    for(let n=0n;n<sign*j;n++)[P,Q]=[N*P+sign*a*Q,sign*b*P+N*Q];
    const P1=N*P+a*Q,Q1=b*P+N*Q,u=(P*P-1n)/a,v=(P1*P1-1n)/a,w=N*u+P*Q;
    const rawC=a+b+2n*(N+1n)*w;
    if(rawC<=0n||gcd(gcd(a,b),rawC)!==g||g*w%(m*E))continue;
    const C=rawC/g,marks=[m,g*u,g*v,g*w/(m*E)];
    if(marks.some(x=>x<=0n)||new Set(marks).size!==4)continue;
    const F=x=>(1n+A*x)*(1n+E*x)*(1n+C*x);
    const twiceFixedRoot = T*((N+1n)*P+a*Q);
    if (twiceFixedRoot%2n) throw Error("fixed root denominator");
    const expectedRoots = [twiceFixedRoot/2n, P*Q*(u+w), P1*Q1*(v+w), 1n+C*marks[3]];
    for (let k=0;k<marks.length;k++) {
      if (F(marks[k]) !== expectedRoots[k]**2n) throw Error("incorrect marked point");
    }
    const filters=primes.map(p=>{
      const n=BigInt(p),aa=Number(A%n),bb=Number(E%n),cc=Number(C%n);
      const squares=new Set(Array.from({length:p},(_,x)=>x*x%p));
      const allowed=Uint8Array.from({length:p},(_,x)=>squares.has(((1+aa*x)%p)*((1+bb*x)%p)*((1+cc*x)%p)%p)?1:0);
      let count=0;for(const y of allowed)count+=y;
      return{p,allowed,count};
    }).sort((x,y)=>x.count/x.p-y.count/y.p);
    let survivors=0;
    const extra=[];
    const wordCount = Math.floor(maximumX/32)+1;
    const masks = new Uint32Array(wordCount);
    masks.fill(0xffffffff);
    for(const filter of filters.slice(0,9)){
      const per = filter.p, words = new Uint32Array(per);
      for(let w=0;w<per;w++){
        let val=0;
        for(let bit=0;bit<32;bit++)if(filter.allowed[(32*w+bit)%per])val|=1<<bit;
        words[w]=val;
      }
      let loc=0;
      for(let i=0;i<wordCount;i++){
        masks[i] &= words[loc++];
        if(loc===per)loc=0;
      }
    }
    const remaining=filters.slice(9);
    for(let i=0;i<wordCount;i++){
      let val=masks[i]>>>0;
      while(val){
        const least=(val&-val)>>>0, bit=31-Math.clz32(least), x=32*i+bit;
        val=(val^least)>>>0;
        if(x===0||x>maximumX||!remaining.every(f=>f.allowed[x%f.p]))continue;
        survivors++;
        const y=BigInt(x);if(marks.includes(y))continue;
        const root=squareRoot(F(y));
        if(root!==null)extra.push({x,y:root.toString()});
      }
    }
    models.push({parameters:row,third_coefficient_digits:C.toString().length,
      regular_and_adjacent_are_distinct:true,small_root_survivors:survivors,extra});
  }
  return{maximum_input:maximumX,moduli:primes,models};
}

function orbitRoots(row,bound){
  const {m,g,A,E,j}=Object.fromEntries(Object.entries(row).map(([k,v])=>[k,BigInt(v)]));
  const a=g*A,b=g*E,N=1n+2n*m*E;
  function at(k){
    let h=k<0n?-k:k, n=N,s=k<0n?-1n:1n, p=1n,q=1n;
    while(h){if(h%2n)[p,q]=[n*p+a*s*q,b*s*p+n*q];h/=2n;if(h)[n,s]=[2n*n*n-1n,2n*n*s];}
    return[p,q];
  }
  const [p,q]=at(j),u=(p*p-1n)/a, rawC=a+b+2n*(N+1n)*(N*u+p*q);
  const [p1]=at(j+1n),marks=new Set([m,g*u,g*(p1*p1-1n)/a,g*(N*u+p*q)/(m*E)]);
  const count=2*bound+1, size=Math.ceil(count/32);
  const bits=new Uint32Array(size),active=new Uint32Array(size);bits.fill(0xffffffff);
  if(count%32) bits[size-1]=0xffffffff >>> (32-count%32);
  for(let i=0;i<size;i++)active[i]=i;
  const known=[0,Number(j),Number(j+1n)];
  for(const pos of known){const n=pos+bound;if(n<0||n>=count)throw Error('baseline index outside search');bits[n>>>5]&=~(1<<(n&31))}
  const initial=count-new Set(known).size;let sieveCount=0,pmax=0,activeCount=size;
  for(let prime=3;prime<=1201&&activeCount;prime+=2){
    let isPrime=true;for(let v=3;v*v<=prime;v+=2)if(prime%v===0){isPrime=false;break}
    if(!isPrime)continue;
    const mod=BigInt(prime), cc=Number(rawC%mod);if(cc===0)continue;
    const nn=Number(N%mod),coeff=(4*nn*nn-2+2*prime)%prime, source=Number(2n*(a+b)%mod);
    const init=Number((a+b+2n*N)%mod),ok=[],squares=new Uint8Array(prime);
    for(let x=0;x<prime;x++)squares[x*x%prime]=1;
    let x=0,y=init;
    do{ok.push(squares[(1+cc*x)%prime]);[x,y]=[y,(coeff*y+source+prime-x)%prime];if(ok.length>prime*prime+1)throw Error("period");}while(x!==0||y!==init);
    for(const pos of known)if(!ok[(pos%ok.length+ok.length)%ok.length])throw Error('known Pell square rejected');
    const period=ok.length, periodic=new Uint32Array(period);
    const offset=(((-bound)%period)+period)%period;
    for(let slot=0;slot<period;slot++){
      let word=0;
      for(let bit=0;bit<32;bit++)if(ok[(offset+32*slot+bit)%period])word|=1<<bit;
      periodic[slot]=word;
    }
    let live=0;
    for(let si=0;si<activeCount;si++){const w=active[si];bits[w]&=periodic[w%period];if(bits[w])active[live++]=w}
    activeCount=live;sieveCount++;pmax=prime;
  }
  const candidates=[];
  for(let i=0;i<activeCount;i++){
    const w=active[i];let v=bits[w];
    while(v){const b=v&(-v);candidates.push(32*w+31-Math.clz32(b)-bound);v=(v^b)>>>0}
  }
  const hits=[];
  for(const k of candidates){
    const [p]=at(BigInt(k)),v=(p*p-1n)/a,t=1n+rawC*v;
    let z=1n<<BigInt(Math.ceil(t.toString(2).length/2));while(true){const y=(z+t/z)/2n;if(y>=z)break;z=y}
    if(z*z===t)hits.push({k,existing:marks.has(g*v),digits:(g*v).toString().length});
  }
  return{row,bound,indices_after_removing_zero_and_two_adjacent:initial,primes_used:sieveCount,last_prime:pmax,final_positions:candidates,verified:hits};
}

const rows = resonantModels(51, 50000);
const direct = scanExtraMarks(rows, 5000000);
if (direct.models.length !== rows.length) throw Error('missing marked model');
const orbits = rows.map(row => orbitRoots(row, 1000000));
const results = direct.models.map((item, index) => {
  const probe = orbits[index];
  if (JSON.stringify(probe.row) !== JSON.stringify(item.parameters)) throw Error('parameter mismatch');
  return { ...item, signed_indices_checked: probe.indices_after_removing_zero_and_two_adjacent,
    primes_used: probe.primes_used, last_orbit_prime: probe.last_prime,
    surviving_indices: probe.final_positions, extra_orbit_points: probe.verified };
});
const packet = { max_h: 51, max_T: 50000, positive_x_bound: 5000000, absolute_orbit_index_bound: 1000000,
  total_models: rows.length, total_direct_model_inputs: rows.length * 5000000,
  total_direct_modular_survivors: results.reduce((n,r) => n + r.small_root_survivors, 0),
  total_nontrivial_signed_indices: results.reduce((n,r) => n + r.signed_indices_checked, 0),
  largest_orbit_prime: Math.max(...results.map(r => r.last_orbit_prime)), models: results };
console.log(JSON.stringify(packet, null, 2));
