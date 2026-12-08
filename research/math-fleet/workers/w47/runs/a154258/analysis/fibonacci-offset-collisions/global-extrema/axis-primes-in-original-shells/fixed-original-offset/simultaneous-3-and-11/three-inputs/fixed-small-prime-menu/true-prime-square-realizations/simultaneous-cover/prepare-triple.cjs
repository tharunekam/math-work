function prepareTriple(cfg,triple,rangePower=43,wheelPower=34,partition=1,bound=32000) {
 const allowed=triple,required=triple;
 const keep=new Set(allowed); const lo=10n**BigInt(rangePower),hi=2n*lo,max=hi*hi+100n,F=[0n,1n];while(F.at(-1)<=max)F.push(F.at(-1)+F.at(-2));
 const lines=new Set;const put=e=>{if(e&&e%2n===0n)lines.add(String(e))};for(const [sq,h] of cfg.seed_lines){for(let i=2;i<F.length;i++){const e=BigInt(h)-(sq?F[i]**2n:F[i]);if(e< -max)break;put(e)}}for(const x of cfg.extra_displacements)put(BigInt(x));for(const d of allowed)if(lines.has(String(d)))throw Error("target in axis lines");
 const geoN=lines.size;for(const h of[3,11,27])for(let i=2;F[i]<9000n;i++)for(let j=2;F[i]+F[j]**2n<9000n;j++){const e=BigInt(h)-F[i]-F[j]**2n;if(!keep.has(Number(e)))put(e)}
 const primes=[];for(let n=2;n<=1000;n++){if(!primes.some(p=>p*p<=n&&n%p===0))primes.push(n)}
 function mod(a,n){return (a%n+n)%n}function inv(a,n){let b=n,u=1n,v=0n;while(b){const t=a/b;[a,b]=[b,a-t*b];[u,v]=[v,u-t*v]}if(a!==1n)throw Error("gcd");return mod(u,n)}
 let Q=1n,R=0n,remaining=[...lines].map(BigInt);const wheel=[];
 const anchor=BigInt(cfg.root.n);
 for(const q of primes){if(q>60)break;let v=q;while(v*q<=60)v*=q;Q*=BigInt(v);wheel.push([q,Number(anchor%BigInt(q))]);remaining=remaining.filter(e=>(anchor*anchor+e)%BigInt(q)!==0n)}
 R=anchor%Q;
 while(true){let best=null;for(const q of primes){const z=BigInt(q);if(Q%z===0n||Q*z>10n**BigInt(wheelPower))continue;const hits=new Uint16Array(q);for(const e of remaining)hits[Number(mod(-e,z))]++;for(let a=1;a<=(q-1)/2;a++){const v=a*a%q;if(allowed.some(d=>(v+d)%q===0))continue;const score=hits[v]/Math.log(q);if(!best||score>best.score)best={q,a,score}}}
 if(!best||best.score<0.15)break;const q=best.q, a=partition && ((q*2654435761+partition*2246822519) % 17 < 9) ? q-best.a : best.a,z=BigInt(q);R+=Q*mod((BigInt(a)-R)*inv(Q%z,z),z);Q*=z;wheel.push([q,a]);remaining=remaining.filter(e=>mod(BigInt(a*a)+e,z)!==0n)}
 const first=lo+mod(R-lo,Q),small=primes.filter(p=>p<=199);function pw(a,e,n){let v=1n;while(e){if(e&1n)v=v*a%n;a=a*a%n;e>>=1n}return v}function strong(n,a){let e=n-1n,k=0;while(!(e&1n)){e/=2n;k++}let x=pw(a,e,n);if(x===1n||x===n-1n)return true;while(--k){x=x*x%n;if(x===n-1n)return true}return false}
 function classify(n){const l=primes.find(q=>n%BigInt(q)===0n&&n>BigInt(q));if(l)return["div",l];if(!strong(n,2n))return["strong",2];if(!strong(n,3n))return["strong",3];return null}
 const flags=new Uint8Array(bound+1);flags.fill(1,2);for(let d=2;d*d<=bound;d++)if(flags[d])for(let k=d*d;k<=bound;k+=d)flags[k]=0;
 const forbidden=[];
 function inverse(a,n){let b=n,u=1,v=0;while(b){const t=Math.floor(a/b);[a,b]=[b,a-t*b];[u,v]=[v,u-t*v]}if(a!==1)throw Error("sieve modulus");return (u%n+n)%n}
 for(let q=2;q<=bound;q++)if(flags[q]){const P=BigInt(q),step=Number(Q%P),start=Number(first%P);if(!step)continue;
   const z=allowed.map(d=>((-d)%q+q)%q),invStep=inverse(step,q),residues=[0];
   for(let a=1;2*a<=q-1;a++){const v=a*a%q;if(v===z[0]||v===z[1]||v===z[2])residues.push(a,q-a)}
   forbidden.push([q,residues.map(a=>((a-start+q)*invStep)%q)])}
 const total=Number((hi-first-1n)/Q+1n);
 function run(from,requested){const limit=Math.max(0,Math.min(requested,total-from)),alive=new Uint8Array(limit);alive.fill(1);
 for(const [q,rows] of forbidden){const off=from%q;for(const r of rows){let i=(r-off+q)%q;for(;i<limit;i+=q)alive[i]=0}}
 const seen=[0,0,0], survivors={wheel_candidates:limit,prime_sieve_survivors:0,prime_roots:0,four_screen_positives:0};
 for(let j=0;j<limit;j++){if(!alive[j])continue;survivors.prime_sieve_survivors++;const k=from+j,m=first+BigInt(k)*Q,C=m*m;
 if(!strong(m,2n)||!strong(m,3n))continue;survivors.prime_roots++;seen[0]++;
 const positives=[],rest=[],counts=[0,0,0];let skip=false;
 for(const d of required){const n=C+BigInt(d);if(!strong(n,2n)||!strong(n,3n)){skip=true;break}const q=cfg.menu.find(x=>x.d===d);positives.push({...q,p:String(n)});counts[[3,11,27].indexOf(q.h)]++}
 if(skip)continue;seen[1]++;survivors.four_screen_positives++;
 for(const e of remaining){const v=C+e;if(v<=2n)continue;const test=classify(v);if(!test){skip=true;break}rest.push([String(e),...test])}if(skip)continue;
 return{m:String(m),positives,counts,root_range:String(lo),axis_catalogue:geoN,union_catalogue:lines.size,remaining:rest,Q:String(Q),R:String(R),wheel,index:k,screened:seen,local_through:60,partition,range_power:rangePower,wheel_power:wheelPower,survivors}}
 return{empty:true,from,limit,wheel,count:remaining.length,screened:seen,survivors,total}
 }
 return{run,wheel,first:String(first),Q:String(Q),total,remaining:remaining.length}
}

module.exports={prepareTriple};
