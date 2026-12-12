const seeds=[[29,157,41],[101,541,137],[1009,5153,1117]],certs=[[130,205],[140,31],[150,177],[160,141],[170,93],[180,7]],primes=certs.map(([m,k])=>BigInt(k)*(1n<<BigInt(m))+1n),axes=[[1n,0n],[-1n,0n],[0n,1n],[0n,-1n]];
function run(seed,h,orthogonal){
 const [p,q,r]=seed.map(BigInt),ps=primes.slice(0,2*h),Q=ps.reduce((a,b)=>a*b,p*q*r),u=Q/p,v=4n*Q/q,w=8n*Q/r;
 const N=[5n*r,5n*(q+4n*p)],M=orthogonal?[-N[1],N[0]]:[3n*r-4n*(q+4n*p),4n*r+3n*(q+4n*p)];
 const actual=new Map(),symbolic=new Map(),mults=new Map();let edges=0,checks=0;
 function words(j){const out=[];for(let i=0;i<3**h;i++){let k=i,z=0n,f=1,s=0;const digits=[];for(const p of ps.slice(j*h,(j+1)*h)){const a=k%3-1;k=Math.floor(k/3);digits.push(a);z+=BigInt(a)*(Q/p);if(a&&!s)s=a;if(!a)f*=2;}out.push({digits,z,f,s,canon:digits.map(a=>a*s).join(',')});}return out;}
 const U=words(0),V=words(1);
 for(const a of axes)for(const b of axes)for(const c of [-1n,0n,1n]){
  const x=a[0]*u+b[0]*v,y=a[1]*u+b[1]*v+c*w,norm=x*x+y*y,proj=x*N[0]+y*N[1],projM=x*M[0]+y*M[1];
  for(const t of U)for(const s of V){
   const X=x+t.z*N[0]+s.z*M[0],Y=y+t.z*N[1]+s.z*M[1],D=String(X*X+Y*Y);let key;
   if(!t.s&&!s.s)key=`zero/${norm}`;
   else if(!s.s)key=`N/${t.canon}/${norm}/${BigInt(t.s)*proj}`;
   else if(!t.s)key=`M/${s.canon}/${norm}/${BigInt(s.s)*projM}`;
   else if(orthogonal)key=`O/${t.canon}/${s.canon}/${BigInt(t.s)*proj}/${BigInt(s.s)*projM}`;
   else key=`G/${t.canon}/${s.digits.map(a=>a*t.s).join(',')}/${BigInt(t.s)*x}/${BigInt(t.s)*y}`;
   if(actual.has(D)&&actual.get(D)!==key)throw Error('unexpected numerical collision');
   if(symbolic.has(key)&&symbolic.get(key)!==D)throw Error('invalid symbolic identity');
   actual.set(D,key);symbolic.set(key,D);
   const mult=(c===0n?2:1)*t.f*s.f;edges+=mult;mults.set(D,(mults.get(D)||0)+mult);
   const active=[c!==0n,...t.digits.map(Boolean),...s.digits.map(Boolean)];
   for(let j=0;j<active.length;j++){if((BigInt(D)%[r,...ps][j]!==0n)!==active[j])throw Error('support');checks++;}
   if(BigInt(D)%p===0n||BigInt(D)%q===0n)throw Error('complementary support');checks+=2;
  }
 }
 const n=8*2**(2*h);if(edges!==n*n)throw Error('incomplete');
 return {seed,h,orthogonal,n,K:actual.size,expected:symbolic.size,maxglobal:Math.max(...mults.values()),edges,word_residue_checks:checks};
}
console.log(JSON.stringify(seeds.flatMap(s=>[1,2,3].flatMap(h=>[true,false].map(o=>run(s,h,o)))),null,2));
