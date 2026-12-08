const W=360360n,M=1852538688000n,N=1746729424440n,P=69847517n,A0=284n,C=45221n;
const ps=[2n,3n,5n,7n,11n,13n,17n];
function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){[a,b]=[b,a%b]}return a}
function powmod(a,e,m){let z=1n;for(a%=m;e>0n;e>>=1n,a=a*a%m)if(e&1n)z=z*a%m;return z}
function inv(a,m){let [r,s,u,v]=[a%m,m,1n,0n];while(s){let q=r/s;[r,s,u,v]=[s,r-q*s,v,u-q*v]}if(r!==1n)throw Error('inverse');return (u%m+m)%m}
function check(x){if(!x)throw Error('check')}
function valuation(x,p){let e=0n;check(x>0n);while(x%p===0n){x/=p;e++}return e}
function tau(d){let t=1;for(const p of ps){let e=0;while(d%p===0n){d/=p;e++}t*=e+1}check(d===1n);return t}
// Independently generate every wheel-smooth D with tau(D)<=13, then filter by gcd.
let smooth=[];
function gen(i,d,t){if(i===6){smooth.push([d,t]);return}let x=d;for(let e=0;t*(e+1)<=13;e++,x*=ps[i])gen(i+1,x,t*(e+1))}
gen(0,1n,1);
let rows=[];
for(let j=1;j<=24;j++)if(![17,19,23].includes(j))for(const [d,t] of smooth){
 if(2*t>j+2||gcd(d,W)!==gcd(BigInt(j),W))continue;
 let b=Math.floor((j+2)/t),k=2n*d*C**BigInt(b-1);check(k<10n**30n);rows.push([j,Number(d),b,String(k)])
}
rows.sort((a,b)=>a[0]-b[0]||a[1]-b[1]);check(rows.length===58&&Math.max(...rows.map(r=>r[2]))===7&&13n**25n<10n**28n);
let limit=0n;while((limit+1n)**2n<=P)limit++;for(let d=2n;d<=limit;d++)check(P%d!==0n);
check(M%W===0n&&N%W===0n&&N%64n===56n&&N%17n===16n&&N%49n===14n&&gcd(P,M)===1n);
for(const p of ps.slice(1))check(M%(p**(valuation(M,p)-1n)*(p-1n))===0n);
let H=M/gcd(M,P-1n)*(P-1n),Q=P*P;
// Solve the two congruences by an independent extended-Euclidean CRT.
let S=((7n-P*powmod(2n,A0,P))*inv(2n,Q)%Q+Q)%Q;
let A=A0+H*(((S-A0)*inv(H,Q)%Q+Q)%Q);
check(A>=Q&&A%H===A0&&A%Q===S&&(P*powmod(2n,A,Q)+2n*A-7n)%Q===0n&&valuation(2n*A-7n,P)===1n);
check((P*powmod(2n,A,M)+2n*A)%M===N);
let cap=2*tau(M),failures=[];for(let j=1;j<=cap;j++)if(2*tau(gcd(N-BigInt(j),M))>j+2)failures.push(j);check(failures.length===0);
let adaptive=[];for(let j=1;j<=24;j++){
 let d=gcd(N-BigInt(j),M),delta=2n*A-BigInt(j),v=valuation(delta,2n),g=2n**(v<A?v:A)*(delta%P===0n?P:1n);
 let known=d/gcd(d,g)*g;let h=known%P===0n?2*tau(known/P):tau(known);check(2*h<=j+2);adaptive.push([j,Number(d),String(g),2*h]);
}
check(adaptive[6][1]===7&&adaptive[6][2]===String(P)&&adaptive[6][3]===8);
let max=rows.reduce((a,r)=>BigInt(r[3])>a?BigInt(r[3]):a,0n);
console.log(JSON.stringify({rows,max_constant:String(max),seed:{p:String(P),trial_limit:Number(limit),a:String(A),H:String(H),S:String(S),M:String(M),N:String(N),delta_mod_p2:String((2n*A-7n)%Q)},fixed_tests:cap,fixed_failures:failures,adaptive,actual_shift7_lower:12}));
