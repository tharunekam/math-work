function actualSquareSearch(d,cfg,limit=60000,from=0) {
 const lo=10n**32n,hi=2n*lo,max=hi*hi+100n,F=[0n,1n];while(F.at(-1)<=max)F.push(F.at(-1)+F.at(-2));
 const lines=new Set;const put=e=>{if(e&&e%2n===0n)lines.add(String(e))};for(const [sq,h] of cfg.seed_lines){for(let i=2;i<F.length;i++){const e=BigInt(h)-(sq?F[i]**2n:F[i]);if(e< -max)break;put(e)}}for(const x of cfg.extra_displacements)put(BigInt(x));if(lines.has(String(d)))throw Error("target in axis lines");
 const geoN=lines.size;for(const h of[3,11,27])for(let i=2;F[i]<9000n;i++)for(let j=2;F[i]+F[j]**2n<9000n;j++){const e=BigInt(h)-F[i]-F[j]**2n;if(e!==BigInt(d))put(e)}
 const primes=[];for(let n=2;n<=1000;n++){if(!primes.some(p=>p*p<=n&&n%p===0))primes.push(n)}
 function mod(a,n){return (a%n+n)%n}function inv(a,n){let b=n,u=1n,v=0n;while(b){const t=a/b;[a,b]=[b,a-t*b];[u,v]=[v,u-t*v]}if(a!==1n)throw Error("gcd");return mod(u,n)}
 let Q=2n,R=1n,remaining=[...lines].map(BigInt);const wheel=[];
 while(true){let best=null;for(const q of primes){const z=BigInt(q);if(Q%z===0n||Q*z>10n**23n)continue;const hits=new Uint16Array(q);for(const e of remaining)hits[Number(mod(-e,z))]++;for(let a=1;a<=(q-1)/2;a++){const v=a*a%q;if((v+d)%q===0)continue;const score=hits[v]/Math.log(q);if(!best||score>best.score)best={q,a,score}}}
 if(!best||best.score<0.15)break;const {q,a}=best,z=BigInt(q);R+=Q*mod((BigInt(a)-R)*inv(Q%z,z),z);Q*=z;wheel.push([q,a]);remaining=remaining.filter(e=>mod(BigInt(a*a)+e,z)!==0n)}
 const first=lo+mod(R-lo,Q),small=primes.filter(p=>p<=199);function pw(a,e,n){let v=1n;while(e){if(e&1n)v=v*a%n;a=a*a%n;e>>=1n}return v}function strong(n,a){let e=n-1n,k=0;while(!(e&1n)){e/=2n;k++}let x=pw(a,e,n);if(x===1n||x===n-1n)return true;while(--k){x=x*x%n;if(x===n-1n)return true}return false}
 const seen=[0,0];for(let k=from;k<from+limit;k++){const m=first+BigInt(k)*Q,C=m*m,p=C+BigInt(d);if(m>=hi)break;if(small.some(q=>m%BigInt(q)===0n||p%BigInt(q)===0n))continue;if(!strong(m,2n)||!strong(p,2n)||!strong(m,3n)||!strong(p,3n))continue;seen[0]++;
 const rest=[];let skip=false;for(const e of remaining){const v=C+e;if(v<=2n)continue;const l=primes.find(q=>v%BigInt(q)===0n&&v>BigInt(q));if(l){rest.push([String(e),"div",l]);continue}const a=!strong(v,2n)?2:!strong(v,3n)?3:0;if(!a){skip=true;break}rest.push([String(e),"strong",a])}if(skip)continue;
 const row=cfg.menu.find(x=>x.d===d);return{m:String(m),p:String(p),d,h:row.h,labels:row.labels,root_range:String(lo),axis_catalogue:geoN,union_catalogue:lines.size,remaining:rest,Q:String(Q),R:String(R),wheel,index:k,screened_pairs:seen[0]}}
 return {d,empty:true,from,limit,wheel,count:remaining.length,screened_pairs:seen[0]}
}
module.exports={actualSquareSearch};
