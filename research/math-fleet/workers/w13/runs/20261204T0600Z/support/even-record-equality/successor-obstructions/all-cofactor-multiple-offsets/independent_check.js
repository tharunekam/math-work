function replay() {
 const W=360360, qs=[5,7,11,13,17,19], N=Math.floor(Math.sqrt(2*19**9));
 const composite=new Uint8Array(N+1), primes=[];
 for(let i=2;i<=N;i++){if(!composite[i])primes.push(i);for(const p of primes){if(i*p>N)break;composite[i*p]=1;if(i%p===0)break;}}
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function egcd(a,b){if(!b)return [a,1,0];const [g,x,y]=egcd(b,a%b);return [g,y,x-Math.floor(a/b)*y];}
 function factors(m){const f=new Map();for(const p of primes){if(p*p>m)break;let e=0;while(m%p===0){m/=p;e++;}if(e)f.set(p,e);}if(m>1)f.set(m,1);return f;}
 function tau(f){return [...f.values()].reduce((a,e)=>a*(e+1),1);}
 function maxTau(B){let M=1,w=1,nodes=0;function visit(i,lim,n,t){nodes++;if(t>M){M=t;w=n;}let x=n;const p=primes[i];for(let e=1;e<=lim;e++){x*=p;if(x>B)break;visit(i+1,e,x,t*(e+1));}}visit(0,Math.floor(Math.log2(B))+1,1,1);return [M,w,nodes];}
 return qs.map(q=>{const B=2*q**((q-1)/2),T=2*q+2,[M,maximizer,nodes]=maxTau(B-1), f=new Map();let cap=0,arg=0,d=1;
 function get(d){if(!f.has(d))f.set(d,factors(B-d));return f.get(d);}
 while(d<B&&d*Math.max(cap+1,3)<=2*M-T){const u=Math.floor((2*tau(get(d))-T)/d);if(u>cap){cap=u;arg=d;}d++;}
 const checked=d-1;
 function witness(strict){for(const p of primes.filter(p=>p>=3&&p<=cap&&p!==q).reverse()){for(let j=1;j<=Math.min(B-1,Math.floor((2*M-T)/p));j++){const f=get(j),e=f.get(p)||0,actual=tau(f)/(e+1)*(e+2);if(actual>=T+p*j+strict)return [p,j,actual];}}return null;}
 const g=gcd(B,W), modulus=W/g,[gg,inv]=egcd(B/g,modulus);if(gg!==1)throw Error("inverse");const residue=((-2*q/g*inv)%modulus+modulus)%modulus;if(cap<3||residue<=Math.max(cap,T-2)||gcd(residue,modulus)!==1)throw Error("residue");
 return {q,B,T,M,maximizer,nodes,cap,arg,checked,tie_or_excess:witness(0),strict_excess:witness(1),modulus,residue};});
}
console.log(JSON.stringify(replay()));
