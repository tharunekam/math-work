const M0=22544121600n,A=147200n,K=160n,Q=23n,J=183n,P0=10900159n;
const extras=[83003n,83009n,83023n,83047n], primes=[2n,3n,5n,7n,11n,13n,17n,23n,...extras], exps=[8,2,2,1,1,1,1,1,1,1,1,1];
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a};
const mod=(a,m)=>(a%m+m)%m;
function power(a,e,m){let x=1n;while(e){if(e&1n)x=x*a%m;a=a*a%m;e>>=1n;}return x;}
function smallPrime(n){if(n<2n)return false;for(let d=2n;d*d<=n;d++)if(n%d===0n)return false;return true;}
const rows=[['1328981',2,[[2,2],[5,1],[66449,1]]],['47843317',2,[[2,2],[3,2],[1328981,1]]],['765493073',3,[[2,4],[47843317,1]]],['198043',2,[[2,1],[3,1],[13,1],[2539,1]]],['3168689',3,[[2,4],[198043,1]]],['120410183',5,[[2,1],[19,1],[3168689,1]]],['740814059',2,[[2,1],[8273,1],[44773,1]]],['254513057779',2,[[2,1],[3,2],[7,1],[31,1],[3821,1],[17053,1]]],['327812818419353',5,[[2,3],[7,1],[23,1],[254513057779,1]]],['134304597402943304428345281065630910407359',3,[[2,1],[3,1],[765493073,1],[120410183,1],[740814059,1],[327812818419353,1]]]];
function check(b){if(!b)throw Error('failed');}
const verified=new Set();for(const [ns,a,fs] of rows){const n=BigInt(ns);let prod=1n;for(const [q,e] of fs){const p=BigInt(q);check(p<100000n?smallPrime(p):verified.has(p));prod*=p**BigInt(e);check(gcd(power(BigInt(a),(n-1n)/p,n)-1n,n)===1n);}check(prod===n-1n&&power(BigInt(a),n-1n,n)===1n);verified.add(n);}
check(primes.every(smallPrime));const M=primes.reduce((a,p,i)=>a*p**BigInt(exps[i]),1n);
let p0=P0, stride=M0;for(const q of extras){while((80n*p0)%q!==1n)p0+=stride;stride*=q;}check(stride===M&&p0<M&&gcd(p0,M)===1n);
const N=(A*p0*p0+K)%M,D=gcd(N-J,M);check(N%360360n===0n&&N%17n===14n&&N%64n===32n&&D===69n*extras.reduce((a,b)=>a*b,1n));
function clippedCount(x){let v=1;for(let i=0;i<primes.length;i++){let e=0,p=primes[i];while(e<exps[i]&&x%p===0n){x/=p;e++;}v*=e+1;}return v;}
const cut=2*exps.reduce((v,e)=>v*(e+1),1),acut=3*cut;check(extras.every(p=>p>BigInt(cut)));
const fails=[],ties=[];for(let j=1;j<=cut;j++){const v=2*clippedCount(N-BigInt(j));if(v>j+2)fails.push(j);if(v===j+2)ties.push(j);}check(!fails.length&&ties.every(j=>j<=Number(K)));
const p=BigInt(rows.at(-1)[0]),r=A*p*p,n=r+K;check(verified.has(p)&&p%M===p0&&p>BigInt(acut)&&80n*p-1n>D*D&&n%M===N&&(n-J)%D===0n&&n-J===Q*(80n*p-1n)*(80n*p+1n)&&gcd(80n*p-1n,80n*p+1n)===1n&&gcd(A,p)===1n&&A===Q*80n**2n&&9*3*2*3===162&&M%A===0n&&4*clippedCount(D)>Number(J+2n));
console.log(JSON.stringify({M:String(M),p0:String(p0),N:String(N),D:String(D),seed:String(p),seed_cert_nodes:rows.length,fixed_checks:cut,adaptive_automatic_threshold:acut,ties,fixed_failures:fails,paired_at_183:2*clippedCount(D),actual_at_183:4*clippedCount(D),budget:Number(J+2n),D_squared:String(D*D),seed_s_minus_one:String(80n*p-1n)}));
