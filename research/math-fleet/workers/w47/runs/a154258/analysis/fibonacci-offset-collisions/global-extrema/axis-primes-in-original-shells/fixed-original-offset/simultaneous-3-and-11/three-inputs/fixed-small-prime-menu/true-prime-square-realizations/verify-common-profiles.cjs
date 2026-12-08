function verifyElliptic(n,record,established){
 const [a,b,x,y,q]=record.map(BigInt);
 function need(p,s){if(!p)throw Error("elliptic "+s)}
 function mod(z){return ((z%n)+n)%n}
 function gcd(a,b){while(b){let u=a%b;a=b;b=u}return a<0n?-a:a}
 function isqrt(n){if(n<2n)return n;let lo=1n,hi=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(hi-lo>1n){const m=(lo+hi)/2n;if(m*m>n)hi=m;else lo=m}return hi*hi<=n?hi:lo}
 need(n>3n&&gcd(n,6n)===1n&&q<n&&established.has(String(q)),"proved predecessor");
 need(q>(isqrt(isqrt(n))+2n)**2n,"Hasse threshold");
 need([a,b,x,y].every(z=>z>=0n&&z<n)&&gcd(4n*a*a*a+27n*b*b,n)===1n&&mod(y*y-x*x*x-a*x-b)===0n,"point and discriminant");
 function twice(P){if(P===null||P[1]===0n)return null;let [X,Y,Z]=P;need(gcd(Y,n)===1n,"tangent unit");let A=X*X%n,B=Y*Y%n,C=B*B%n,D=mod(2n*((X+B)**2n-A-C)),E=mod(3n*A+a*Z**4n),F=E*E%n;let U=mod(F-2n*D),V=mod(E*(D-U)-8n*C),W=mod(2n*Y*Z);return[U,V,W]}
 function plus(P,Q){if(P===null)return Q;if(Q===null)return P;const [x,y,z]=P,[u,v,w]=Q;const A=mod(x*w*w),B=mod(u*z*z),C=mod(y*w*w*w),D=mod(v*z*z*z);const H=mod(B-A),R=mod(D-C);if(!H){if(!R)return twice(P);need(gcd(R,n)===1n&&mod(C+D)===0n,"vertical branch");return null}need(gcd(H,n)===1n,"chord unit");let hh=H*H%n,hhh=hh*H%n,V=A*hh%n,A1=mod(R*R-hhh-2n*V);return [A1,mod(R*(V-A1)-C*hhh),mod(H*z*w)]}
 let N=q,P=[x,y,1n],S=null;while(N){if(N&1n)S=plus(S,P);N>>=1n;if(N)P=twice(P)}need(S===null,"prime scalar annihilation");return 1
}
function primeGraph(certificates){
 function insist(x,why){if(!x)throw Error(why)}
 function power(a,n,p){let y=1n;for(const bit of n.toString(2)){y=y*y%p;if(bit==="1")y=y*a%p}return y}
 function gcd(a,b){while(b){const x=a%b;a=b;b=x}return a<0n?-a:a}
let primes=new Set, edges=0;
 for(const [s,cert]of certificates){const p=BigInt(s);insist(!primes.has(s)&&p>=2n,"node");if(cert==="trial"){insist(p<100000000n,"trial bound");const n=Number(p);for(let i=2;i*i<=n;i++)insist(n%i!==0,"trial primality")}else if(cert.curve){edges+=verifyElliptic(p,cert.curve,primes)}else if(!Array.isArray(cert)){
 const trace=BigInt(cert.trace),D=trace*trace-4n;insist(p>2n&&p%2n===1n&&gcd(D,p)===1n,"separable quadratic");
 const norm=v=>((v%p)+p)%p;const mul=([a,b],[c,d])=>[norm(a*c-b*d),norm(a*d+b*c+trace*b*d)];
 function zpow(e){let y=[1n,0n],base=[0n,1n];while(e){if(e%2n)y=mul(y,base);e/=2n;if(e)base=mul(base,base)}return y}
 const N=p+1n,v=zpow(N);insist(v[0]===1n&&v[1]===0n,"norm-one exponent");let F=1n;const qs=new Set;
 for(const [j,e] of cert.factors){insist(primes.has(j)&&!qs.has(j)&&Number.isInteger(e)&&e>0,"quadratic proven predecessor");qs.add(j);const q=BigInt(j);insist(N%q===0n,"quadratic order divisor");F*=q**BigInt(e);const [a,b]=zpow(N/q);insist(gcd(gcd(a-1n,p),b)===1n,"order persists at each prime divisor");edges++}
 insist(N%F===0n&&(F-1n)*(F-1n)>p,"quadratic factored portion")
}else{
 let F=1n,qs=new Set;for(const [j,e,w]of cert){insist(primes.has(j)&&!qs.has(j)&&Number.isInteger(e)&&e>=1,"proved predecessor");qs.add(j);const q=BigInt(j),a=BigInt(w);F*=q**BigInt(e);insist(power(a,p-1n,p)===1n&&gcd(power(a,(p-1n)/q,p)-1n,p)===1n,"Pocklington congruences");edges++}insist((p-1n)%F===0n&&F*F>p,"large known part")}primes.add(s)}

return {primes,edges};
}
function replayTrueSquare(pack){
 const s=pack.search,m=BigInt(s.m),p=BigInt(s.p),C=m*m;const check=(b,t)=>{if(!b)throw Error(t)};const {primes,edges}=primeGraph(pack.certificate);check(primes.has(s.m)&&primes.has(s.p)&&p===C+BigInt(s.d),"actual pair");function pow(a,e,n){let r=1n;for(const bit of e.toString(2)){r=r*r%n;if(bit==="1")r=r*a%n}return r}
 const f=[0n,1n],bound=C+24n;while(f.at(-1)<4n*bound)f.push(f.at(-1)+f.at(-2));const axes=new Set;for(const a of [f.slice(2),f.slice(2).map(x=>x*x)]){for(let i=1;i<a.length&&a[i]-a[i-1]<=bound;i++){for(let j=i-1;j>=0;j--){const v=a[i]-a[j];if(v>bound)break;axes.add(v)}}}
 const up=[3n,11n,27n];const by=new Map,small=new Map;for(let t=2;f[t]*f[t]<bound;t++)for(let i=2;i<f.length;i++){const u=f[i]+f[t]**2n;if(u>bound)break;if(u%2n!==1n)continue;for(let k=0;k<3;k++){const d=up[k]-u;if(C+d<=2n)continue;by.set(d,(by.get(d)||0)|(1<<k));if(u<9000n){const v=small.get(d)||[];v.push([Number(up[k]),i,t]);small.set(d,v)}}}
 const req=new Map;let axis=0,cross=0;for(const [d,mask]of by){const ax=axes.has(d<0n?-d:d),shared=(mask&(mask-1))!==0;if(ax)axis++;if(shared)cross++;if(d!==0n&&(ax||shared||small.has(d)&&d!==BigInt(s.d)))req.set(d,0)}
 check(!req.has(BigInt(s.d))&&s.h===Number(up[Math.log2(by.get(BigInt(s.d)))]),"designated input geometry");const labels=small.get(BigInt(s.d)).map(x=>JSON.stringify(x)).sort();check(JSON.stringify(labels)===JSON.stringify(s.labels.map(([i,j])=>JSON.stringify([s.h,i,j])).sort()),"positive labels");
 const rem=new Map(s.remaining.map(([d,t,w])=>[d,[t,BigInt(w)]]));let wheel=0,proper=0,strong=0;
 for(const d of req.keys()){const n=C+d;const q=s.wheel.map(z=>BigInt(z[0])).find(q=>q>1n&&n>q&&n%q===0n);if(q){wheel++;continue}const z=rem.get(String(d));check(z,"missing "+d);const [t,a]=z;check(a>1n&&a<n,"proper witness");if(t==="div"){check(n%a===0n,"division");proper++;continue}
 check(t==="strong"&&n%2n===1n,"odd");let e=n-1n,k=0;while(!(e&1n)){k++;e/=2n}let x=pow(a,e,n);check(x!==1n&&x!==n-1n,"first strong");for(let j=1;j<k;j++){x=x*x%n;check(x!==n-1n,"squaring")}strong++}
 return{d:s.d,h:s.h,m:s.m,p:s.p,all_distinct_positive_residual_displacements:by.size,actual_axis_displacements:axis,actual_shared_displacements:cross,complete_small_original_fibers:small.size,small_positive_labels:labels.map(JSON.parse),composite_obligations:req.size,proper_wheel_divisors:wheel,additional_proper_divisors:proper,strong_composites:strong,certified_prime_nodes:primes.size,prime_factor_edges:edges,exit:0}
}
function replayMany(pack,anchor){
 const s=pack.search,m=BigInt(s.m),C=m*m, positives=new Map(s.positives.map(x=>[BigInt(x.d),x]));const check=(b,t)=>{if(!b)throw Error(t)};const {primes,edges}=primeGraph(pack.certificate);check(primes.has(s.m),"root"); for (const [d,x] of positives) check(primes.has(x.p)&&BigInt(x.p)===C+d,"genuine indexed prime");for(let k=1;k<=s.local_through;k++)check((m-BigInt(anchor))%BigInt(k)===0n,"root residue");function pow(a,e,n){let r=1n;for(const bit of e.toString(2)){r=r*r%n;if(bit==="1")r=r*a%n}return r}
 const f=[0n,1n],bound=C+24n;while(f.at(-1)<4n*bound)f.push(f.at(-1)+f.at(-2));const axes=new Set;for(const a of [f.slice(2),f.slice(2).map(x=>x*x)]){for(let i=1;i<a.length&&a[i]-a[i-1]<=bound;i++){for(let j=i-1;j>=0;j--){const v=a[i]-a[j];if(v>bound)break;axes.add(v)}}}
 const up=[3n,11n,27n];const by=new Map,small=new Map;for(let t=2;f[t]*f[t]<bound;t++)for(let i=2;i<f.length;i++){const u=f[i]+f[t]**2n;if(u>bound)break;if(u%2n!==1n)continue;for(let k=0;k<3;k++){const d=up[k]-u;if(C+d<=2n)continue;by.set(d,(by.get(d)||0)|(1<<k));if(u<9000n){const v=small.get(d)||[];v.push([Number(up[k]),i,t]);small.set(d,v)}}}
 const req=new Map;let axis=0,cross=0;for(const [d,mask]of by){const ax=axes.has(d<0n?-d:d),shared=(mask&(mask-1))!==0;if(ax)axis++;if(shared)cross++;if(d!==0n&&(ax||shared||small.has(d)&&!positives.has(d)))req.set(d,0)}
 const labels=[]; for(const [d,x] of positives){check(!req.has(d)&&x.h===Number(up[Math.log2(by.get(d))]),"designated geometry");const witness=small.get(d).map(z=>JSON.stringify(z)).sort();check(JSON.stringify(witness)===JSON.stringify(x.labels.map(([i,j])=>JSON.stringify([x.h,i,j])).sort()),"labels");labels.push(...witness)}
 const rem=new Map(s.remaining.map(([d,t,w])=>[d,[t,BigInt(w)]]));let wheel=0,proper=0,strong=0;
 for(const d of req.keys()){const n=C+d;const q=s.wheel.map(z=>BigInt(z[0])).find(q=>q>1n&&n>q&&n%q===0n);if(q){wheel++;continue}const z=rem.get(String(d));check(z,"missing "+d);const [t,a]=z;check(a>1n&&a<n,"proper witness");if(t==="div"){check(n%a===0n,"division");proper++;continue}
 check(t==="strong"&&n%2n===1n,"odd");let e=n-1n,k=0;while(!(e&1n)){k++;e/=2n}let x=pow(a,e,n);check(x!==1n&&x!==n-1n,"first strong");for(let j=1;j<k;j++){x=x*x%n;check(x!==n-1n,"squaring")}strong++}
 return{m:s.m,complete_small_true_primes:s.positives,number_by_input:s.counts,common_cutoff:s.local_through,all_distinct_positive_residual_displacements:by.size,actual_axis_displacements:axis,actual_shared_displacements:cross,complete_small_original_fibers:small.size,small_positive_labels:labels.map(JSON.parse),composite_obligations:req.size,proper_wheel_divisors:wheel,additional_proper_divisors:proper,strong_composites:strong,certified_prime_nodes:primes.size,prime_factor_edges:edges,exit:0}
}

module.exports={replayMany};
