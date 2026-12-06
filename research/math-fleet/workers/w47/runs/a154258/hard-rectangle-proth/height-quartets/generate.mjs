function makeCover(k) {
  if(k<5 || k%3===0) throw Error("need a positive odd Fibonacci square");
  const f=[0n,1n];
  for(let i=2;i<=2*k;i++)f.push(f[i-1]+f[i-2]);
  const H=[2*k-2,k,k,k],shift=f[k]*f[k], offsets=new Set();
  const counts=[];
  for(let j=0;j<4;j++) {
    const K=H[j]-1;
    let eligible=0,oddResidual=0;
    for(let s=2;s<=K;s++) for(let t=2;t<=K;t++){
      if(!(f[s]%2n || f[t]%2n)) continue;
      eligible++;
      const delta=shift+BigInt(j)-f[s]-f[t]*f[t];
      if(delta===0n) throw Error("winning shift admitted before threshold");
      if(delta%2n!==0n) continue;
      oddResidual++;
      offsets.add(delta.toString());
    }
    counts.push([eligible,oddResidual]);
  }
  let live=[...offsets].map(BigInt),a=0n,M=1n;
  const choices=[];
  const small=[];
  for(let q=3;live.length;q+=2) {
    if(small.some(p=>p*p<=q && q%p===0)) continue;
    small.push(q);
    const Q=BigInt(q), bins=new Int32Array(q);
    const ids=live.map(v=> Number(((-v%Q)+Q)%Q));
    for(const id of ids) bins[id]++;
    let id=1;
    for(let x=2;x<q;x++) if(bins[x]>bins[id]) id=x;
    if(!bins[id]) continue;
    const old=live.length;
    live=live.filter((_,i)=>ids[i]!==id);
    let x=0n;while((a+M*x)%Q!==BigInt(id)) x++;
    a+=M*x; M*=Q;
    choices.push([q,id,old-live.length]);
  }
  const k2=M.toString(2).length+19;
  let inv=1n;
  for(let j=0;j<k2;j++)inv=(inv%2n ? inv+M : inv)/2n;
  let bmin=(((a-1n)*inv)%M+M)%M;
  if(bmin%2n===0n)bmin+=M;
  return {k,H,counts,shift:String(shift),unique_even_offsets:offsets.size,cover:choices,M:String(M),a:String(a),power:k2,b0:String(bmin)};
}
function pow(a,e,n){let b=1n;while(e){if(e%2n)b=b*a%n;a=a*a%n;e/=2n;}return b;}
function jacobi(a,n){let s=1;a%=n;while(a){while(!(a%2n)){a/=2n;if(n%8n===3n||n%8n===5n)s=-s;}[a,n]=[n,a];if(a%4n===3n&&n%4n===3n)s=-s;a%=n;}return n===1n?s:0;}
function search(x){
 const M=BigInt(x.M),b0=BigInt(x.b0),e=BigInt(x.power),z=1n<<e, start=b0*z+1n,step=2n*M*z,lim=40000,N=20000,skip=new Uint8Array(N),sieve=new Uint8Array(lim);
 for(let q=2;q<lim;q++){if(sieve[q])continue;for(let i=2*q;i<lim;i+=q)sieve[i]=1;
 const Q=BigInt(q),d=step%Q;if(!d)continue;const r=Number((Q-start%Q)*pow(d,Q-2n,Q)%Q);for(let j=r;j<N;j+=q)skip[j]=1;}
 for(let j=0;j<N;j++){if(skip[j])continue;const b=b0+2n*BigInt(j)*M,p=b*z+1n;if(b>=z)throw Error("ran out");
 let a=2n;while(jacobi(a,p)!==-1&&a<500n)a++;if(a===500n)continue;
 if(pow(a,(p-1n)/2n,p)===p-1n)return {k:x.k,j,a:String(a),b:String(b),p:String(p)};}
 throw Error("no prime");}

const cases = [13, 25, 26, 49, 73];
for (const k of cases) {
  const c = makeCover(k);
  const v = search(c);
  console.log(JSON.stringify({
    k, least_max_indices: c.H, first_input: String(BigInt(v.p) + BigInt(c.shift)),
    p: v.p, proth_base: v.a, odd_multiplier: v.b, exponent: c.power,
    progression_trial: v.j, cover_modulus: c.M, prime_residue: c.a,
    cover: c.cover, eligible_earlier_pairs: c.counts.map(r => r[0]),
    odd_earlier_residuals: c.counts.map(r => r[1])
  }));
}
