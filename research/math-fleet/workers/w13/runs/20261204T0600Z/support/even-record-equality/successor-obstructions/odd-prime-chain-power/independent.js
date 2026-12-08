const L=720720,Q=43286443200,J=1000000,mods=[64,27,25,49,121,169],small=[17,19,23,43];
function gcd(a,b){while(b){[a,b]=[b,a%b]}return Math.abs(a)}
function pow7(b,m){let x=1;for(let i=0;i<7;i++)x=x*b%m;return x}
function modPow(a,e,m){let x=1n;while(e){if(e&1n)x=x*a%m;a=a*a%m;e>>=1n}return x}
function crt(ms,rs){let a=0n,M=1n;for(let i=0;i<ms.length;i++){const m=BigInt(ms[i]),r=BigInt(rs[i]);let u=M%m,v=m,s=1n,t=0n;while(v){let q=u/v;[u,v]=[v,u-q*v];[s,t]=[t,s-q*t]}if(u!==1n)throw Error('CRT');const k=((r-a)%m*s%m+m)%m;a+=M*k;M*=m}return a}
const sieve=new Uint8Array(L+2);for(let p=2;p*p<sieve.length;p++)if(!sieve[p])for(let t=p*p;t<sieve.length;t+=p)sieve[t]=1;
const P=[];for(let p=17;p<=L+1;p++)if(!sieve[p]&&L%(p-1)===0)P.push(p);
if(P.length!==75||sieve[47]||P.includes(47))throw Error('prime list');
const S=P.reduce((a,p)=>a*BigInt(p),BigInt(Q)),M=BigInt(Q)*small.reduce((a,p)=>a*BigInt(p),1n);
function tauQ(x){let v=1;for(const p of [2,3,5,7,11,13]){let h=1;while(x%p===0){x/=p;h++}v*=h}if(x!==1)throw Error('tau');return v}
const rows=[];
for(const j of [8,16,24]){
  const c=j+1,br=mods.map(m=>{let best=m,b0=-1;for(let b=0;b<m;b++){const z=(pow7(b,m)+c)%m;if(z%gcd(m,L)===0&&z<best){best=z;b0=b}}return b0});
  const bQ=Number(crt(mods,br)),eQ=Number((modPow(BigInt(bQ),7n,BigInt(Q))+BigInt(c))%BigInt(Q));
  if(eQ%L)throw Error('wheel');
  const v=new Uint32Array(J+1);for(let k=1;k<=J;k++){v[k]=2*tauQ(gcd(eQ-k,Q));if(v[k]>k+2)throw Error('baseline')}
  const choices=[];
  for(const p of P){const bad=new Uint8Array(p);for(let k=1;k<=J;k++)if(2*v[k]>k+2)bad[k%p]=1;let best=p,b0=-1;for(let b=0;b<p;b++){const a=(pow7(b,p)+c)%p;if((a+1)%p&&!bad[a]&&a<best){best=a;b0=b}}if(b0<0)throw Error('no residue');choices.push([p,best,b0]);for(let k=best||p;k<=J;k+=p){v[k]*=2;if(v[k]>k+2)throw Error('overflow')}}
  const b=crt([Q,...P],[bQ,...choices.map(x=>x[2])]),E=b**7n+BigInt(c),nS=(modPow(47n,E,S)+E-1n)%S;
  if(E%BigInt(L)||nS%BigInt(Q)!==BigInt(eQ)||choices.some(([p,a])=>nS%BigInt(p)!==BigInt(a)||(E+1n)%BigInt(p)===0n))throw Error('N');
  // Recompute the complete million-shift test from the final CRT residues.
  const w=new Uint32Array(J+1);for(let k=1;k<=J;k++)w[k]=2*tauQ(gcd(eQ-k,Q));for(const [p,a] of choices)for(let k=a||p;k<=J;k+=p)w[k]*=2;
  let max_lower=0,tight=0;for(let k=1;k<=J;k++){if(w[k]!==v[k]||w[k]>k+2)throw Error('final');max_lower=Math.max(max_lower,w[k]);if(w[k]===k+2)tight++}
  rows.push({j,bQ,eQ,b:b.toString(),nM:(nS%M).toString(),choices,lower:Array.from(w.slice(1,25)),tested:J,max_lower,tight});
}
console.log(JSON.stringify({period:S.toString(),small_modulus:M.toString(),rows}));
