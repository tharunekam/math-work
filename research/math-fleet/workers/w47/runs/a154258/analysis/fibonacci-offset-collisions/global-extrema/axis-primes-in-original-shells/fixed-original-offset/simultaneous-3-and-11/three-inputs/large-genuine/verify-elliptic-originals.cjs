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
function verifyLargeTriple(root,positive){
 function insist(x,why){if(!x)throw Error(why)}
 function power(a,n,p){let y=1n;for(const bit of n.toString(2)){y=y*y%p;if(bit==="1")y=y*a%p}return y}
 function gcd(a,b){while(b){const x=a%b;a=b;b=x}return a<0n?-a:a}
 const m=BigInt(root.m),k=BigInt(root.k),T=2n**BigInt(root.n),M=m*m;insist(k>0n&&k<T&&k%2n===1n&&m===k*T+1n&&power(BigInt(root.base),(m-1n)/2n,m)===m-1n,"root Proth proof");
 const seen=new Map;let factors=0,strong=0;for(const [d,type,b] of root.rejections){insist(!seen.has(d),"repeated displacement");seen.set(d,true);let n=M+BigInt(d),a=BigInt(b);insist(n>=3n&&a>1n&&a<n,"negative domain");
 if(type==="factor"){insist(n%a===0n,"divisor");factors++;continue}insist(type==="strong"&&n%2n===1n,"strong format");let u=n-1n,e=0;while(u%2n===0n){e++;u/=2n}let v=power(a,u,n);insist(v!==1n&&v!==n-1n,"initial strong congruence");for(let j=1;j<e;j++){v=v*v%n;insist(v!==n-1n,"strong squaring")}strong++}
 const bound=M+24n,f=[0n,1n];while(f.at(-1)<4n*bound)f.push(f.at(-1)+f.at(-2));const fib=f.slice(2),axes=new Set;for(let arr of [fib,fib.map(n=>n*n)])for(let i=1;i<arr.length&&arr[i]-arr[i-1]<=bound;i++)for(let j=i-1;j>=0;j--){let d=arr[i]-arr[j];if(d>bound)break;axes.add(d)}
 let shifts=new Set;for(let t=2;f[t]*f[t]<=bound;t++){let square=f[t]*f[t];for(let i=2;i<f.length;i++){let v=f[i]+square;if(v>bound)break;if(v%2n===1n)shifts.add(v)}}
 const actualAxes=[0,0,0],common=[0,0,0],hh=[3n,11n,27n],pairs=[[0,1],[0,2],[1,2]];for(const v of shifts){for(let j=0;j<3;j++){let d=hh[j]-v;if(M+d<3n||!d)continue;if(axes.has(d>0n?d:-d)){insist(seen.has(String(d)),"uncovered actual axis");actualAxes[j]++}}
 for(let j=0;j<3;j++){const [a,b]=pairs[j],d=hh[a]-v;if(M+d>=3n&&d!==0n&&shifts.has(v+hh[b]-hh[a])){insist(seen.has(String(d)),"uncovered actual shared prime");common[j]++}}}
 insist(root.m===positive.m,"positive root");let primes=new Set,edges=0;
 for(const [s,cert]of positive.certificates){const p=BigInt(s);insist(!primes.has(s)&&p>=2n,"node");if(cert==="trial"){insist(p<100000000n,"trial bound");const n=Number(p);for(let i=2;i*i<=n;i++)insist(n%i!==0,"trial primality")}else if(cert.curve){edges+=verifyElliptic(p,cert.curve,primes)}else if(!Array.isArray(cert)){
 const trace=BigInt(cert.trace),D=trace*trace-4n;insist(p>2n&&p%2n===1n&&gcd(D,p)===1n,"separable quadratic");
 const norm=v=>((v%p)+p)%p;const mul=([a,b],[c,d])=>[norm(a*c-b*d),norm(a*d+b*c+trace*b*d)];
 function zpow(e){let y=[1n,0n],base=[0n,1n];while(e){if(e%2n)y=mul(y,base);e/=2n;if(e)base=mul(base,base)}return y}
 const N=p+1n,v=zpow(N);insist(v[0]===1n&&v[1]===0n,"norm-one exponent");let F=1n;const qs=new Set;
 for(const [j,e] of cert.factors){insist(primes.has(j)&&!qs.has(j)&&Number.isInteger(e)&&e>0,"quadratic proven predecessor");qs.add(j);const q=BigInt(j);insist(N%q===0n,"quadratic order divisor");F*=q**BigInt(e);const [a,b]=zpow(N/q);insist(gcd(gcd(a-1n,p),b)===1n,"order persists at each prime divisor");edges++}
 insist(N%F===0n&&(F-1n)*(F-1n)>p,"quadratic factored portion")
}else{
 let F=1n,qs=new Set;for(const [j,e,w]of cert){insist(primes.has(j)&&!qs.has(j)&&Number.isInteger(e)&&e>=1,"proved predecessor");qs.add(j);const q=BigInt(j),a=BigInt(w);F*=q**BigInt(e);insist(power(a,p-1n,p)===1n&&gcd(power(a,(p-1n)/q,p)-1n,p)===1n,"Pocklington congruences");edges++}insist((p-1n)%F===0n&&F*F>p,"large known part")}primes.add(s)}
 const taken=[new Set,new Set,new Set],ct=[0,0,0];for(const {h,p,i,j}of positive.witnesses){const n=BigInt(p),pos=hh.indexOf(BigInt(h)),delta=M-n;
 insist(pos>=0&&primes.has(p)&&n%2n===1n&&i>1&&j>1&&(f[i]%2n||f[j]%2n)&&n+f[i]+f[j]*f[j]===M+BigInt(h),"original positive equation");
 insist(!axes.has(delta>0n?delta:-delta)&&delta!==0n,"nonaxis actual prime");[p,i,j].forEach((v,k)=>{insist(!taken[k].has(v),"witness collision");taken[k].add(v)});ct[pos]++}
 return {root:root.m,root_digits:root.m.length,admissible_distinct_shifts:shifts.size,all_axis_magnitudes:axes.size,original_axis_residuals:actualAxes,paired_common_residuals:common,proper_factors:factors,strong_composites:strong,certified_positive_nodes:primes.size,certified_factor_edges:edges,witnesses_per_input:ct,largest_witness_digits:Math.max(0,...positive.witnesses.map(x=>x.p.length)),exit:0}
}
const fs=require("node:fs");for(const f of process.argv.slice(2)){const p=JSON.parse(fs.readFileSync(f));console.log(JSON.stringify(verifyLargeTriple(p.root,p.positive)))}
