const j=(v)=>JSON.stringify(v,(_,a)=>typeof a==='bigint'?a.toString():a);
const abs=n=>n<0n?-n:n;
function gcd(a,b){while(b)[a,b]=[b,a%b];return abs(a)}
const lcm=(a,b)=>a/gcd(a,b)*b;
function q(n,d=1n){if(!d)throw Error('zero denom');if(d<0n){n=-n;d=-d}let g=gcd(n,d);return [n/g,d/g]}
const Q=(n)=>q(BigInt(n)),add=(x,y)=>q(x[0]*y[1]+x[1]*y[0],x[1]*y[1]),neg=x=>[-x[0],x[1]],sub=(x,y)=>add(x,neg(y)),mul=(x,y)=>q(x[0]*y[0],x[1]*y[1]),div=(x,y)=>q(x[0]*y[1],x[1]*y[0]),cmp=(x,y)=>{let d=sub(x,y)[0];return d<0n?-1:d>0n?1:0},sq=x=>mul(x,x);
function isqrt(n){if(n<0n)throw Error("negative");if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}} 
const exact=n=>{if(n<0n)return null;let s=isqrt(n);return s*s===n?s:null};
function divis(n){let r=[];for(let i=1n;i*i<=n;i++)if(n%i===0n){r.push(i);if(i*i!==n)r.push(n/i)}return r}
function radDiv(n){n=abs(n);if(!n)throw Error('equal slopes');let ds=[1n];for(let p=2n;p*p<=n;p+=p===2n?1n:2n)if(n%p===0n){while(n%p===0n)n/=p;ds.push(...ds.map(d=>d*p))}if(n>1n)ds.push(...ds.map(d=>d*n));return ds}
function fd(a,b){let k=a/b;return a%b && ((a<0n)!==(b<0n))?k-1n:k}
function cf(D,k,Umax){let h=isqrt(D),N=k*k,Z=[];if(h*h===D){for(let f of divis(N)){let e=N/f;if(e<=f||(e-f)%(2n*h)||((e+f)&1n))continue;let X=(e+f)/2n,Y=(e-f)/(2n*h);if(X<=Umax)Z.push([X,Y])}return Z}let vmax=isqrt((Umax*Umax-N)/D);for(let g of divis(k)){let M=N/(g*g),vm=vmax/g;if(vm<1n)continue;for(let t=0,m=Number(M),dd=Number(D%M);t<m;t++){if(m>=80000000)throw Error("residue envelope");if(t*t%m!==dd)continue;let z=BigInt(t);let P=-z,Q=M,pp=0n,pm=1n,qp=1n,qm=0n;while(true){let a=fd(P+h+(Q<0n?1n:0n),Q),p=a*pm+pp,q=a*qm+qp;if(q>vm)break;let u=M*p+z*q;if(u>0n&&u*g<=Umax&&u*u-D*q*q===M)Z.push([g*u,g*q]);P=a*Q-P;if((D-P*P)%Q)throw Error('integercf');Q=(D-P*P)/Q;if(!Q)throw Error('zero');[pp,pm]=[pm,p];[qp,qm]=[qm,q]}}}return Z}
function fullABC(A,T){let S=[...A].sort((a,b)=>a<b?-1:1),[a,b,c]=S[1]-S[0]<=S[2]-S[1]?[S[0],S[1],S[2]]:[S[1],S[2],S[0]],ds=radDiv((c-a)*(c-b)),hits=new Map(),norms=0;for(let d of ds){let Z=cf(a*b*d,b-a,2n*a*b*T+a+b);norms+=Z.length;for(let [u,y]of Z){if((u-a-b)%(2n*a*b))continue;let t=(u-a-b)/(2n*a*b);if(t<=0n||t>T||(1n+c*t)%d||exact((1n+c*t)/d)===null)continue;let w=exact(A.reduce((n,i)=>n*(1n+i*t),1n));if(w===null)throw Error('root');hits.set(String(t),w)}}return{A:S,projection:[a,b,c],classes:ds.length,norms,marks:[...hits].sort((x,y)=>BigInt(x[0])<BigInt(y[0])?-1:1)}}

// Source functions from W10 87fd680a master exact-search-optimized.js.
const T=10n**BigInt(process.argv[2]||150);
for(let A of [[4n,17n,89n],[17n,89n,4870844n],[1n,2n,1217711n]]){
 let result=fullABC(A,T);
 let inputs=A[0]===1n?[4n,220n,1104n,608854n]:[1n,55n,276n];
 if(!inputs.every(x=>result.marks.some(row=>BigInt(row[0])===x)))throw Error('missing control');
 console.log(j({bound:T,...result}));
}
