import fs from "node:fs";
const data=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const z=n=>[BigInt(n),0n], add=(x,y)=>[x[0]+y[0],x[1]+y[1]], sub=(x,y)=>[x[0]-y[0],x[1]-y[1]], mul=(x,y)=>[x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1]];
const ph=[0n,1n], ip=[-1n,1n], rt=[-1n,2n], zero=z(0), one=z(1);
function powPhi(e){let a=one;for(let j=0;j<Math.abs(e);++j)a=mul(a,e<0?ip:ph);return a;}
function sg(a){return Number(a>0n)-Number(a<0n);}
function sign(x){const a=2n*x[0]+x[1],b=x[1];if(!a)return sg(b);if(!b||sg(a)===sg(b))return sg(a);return sg(a)*sg(a*a-5n*b*b);}
const cmp=(a,b)=>sign(sub(a,b));
const val=(x,axis)=>x===null?zero:axis===0?mul(rt,powPhi(x)):powPhi(2*x);
const upper=powPhi(2);
function verifyPacket(c){const T=c.period;const par=c.parity,k=2,L=36;const D=100000000n,A=1823516n,B=187335337n; // endpoints A/D and B/D
 const pos=(n,m)=>(n%m+m)%m;
 function outside(x,y){if(cmp(mul(z(D),y),z(A))<=0)return true;if(cmp(mul(z(D),x),z(B))>=0)return true;return false;}
 const cols=c.primeResidues.map(([v,T,r])=>{const p=BigInt(v),f=[];let a=0n,b=1n;for(let j=0;j<T;j++){f.push(a);[a,b]=[b,(a+b)%p]}if(a!==0n||b!==1n)throw Error("period");return{p,T,f,r:BigInt(r)}});
 function unit(i,j){const a=i%3!==0,b=j%3!==0;if(!(a||b)||(1+Number(a)+Number(b))%2!==par)return false;for(const p of cols)if((p.f[i%p.T]+p.f[j%p.T]**2n)%p.p===p.r)return false;return true;}
 const ds=val(-L-1,0),dt=val(-L-1,1);
 if(!outside(zero,add(ds,dt))||cmp(mul(z(D),val(5,0)),z(B))<0||cmp(mul(z(D),val(4,1)),z(B))<0)throw Error("tails");
 let inside=0,excluded=0,rows=0,columns=0;const covered=[];
 for(let i=-L;i<=4;i++){const s=pos(2*k+i,T),x=val(i,0);if(!outside(x,add(x,dt))){for(let j=0;j<T;j++)if(unit(s,j))throw Error("unexpected linear tail");rows++;covered.push(["s",s]);}}
 for(let j=-L;j<=3;j++){const t=pos(k+j,T),x=val(j,1);if(!outside(x,add(x,ds))){for(let i=0;i<T;i++)if(unit(i,t))throw Error("unexpected square tail");columns++;covered.push(["t",t]);}}
 for(let i=-L;i<=4;i++)for(let j=-L;j<=3;j++){const x=add(val(i,0),val(j,1));if(!outside(x,x)){inside++;if(unit(pos(2*k+i,T),pos(k+j,T)))covered.push(["finite",i,j]);else excluded++;}}
 const q=BigInt(c.auxiliaryPrime),f=[];let a=0n,b=1n;for(let i=0;i<c.auxiliaryPeriod;i++){f.push(a);[a,b]=[b,(a+b)%q]}if(a!==0n||b!==1n)throw Error("aux return");
 const rejected=new Set;for(const x of f)for(const y of f)rejected.add(String((x+y*y)%q));
 const R=BigInt(c.residue),M=BigInt(c.modulus);if(R%2n!==BigInt(par)||M%q||R%q!==BigInt(c.auxiliaryResidue))throw Error("crt base");
 for(const col of cols){if(M%col.p||R%col.p!==col.r||rejected.has(String(((R-col.p)%q+q)%q)))throw Error("exceptional prime protection");}
 return {parity:par,index_period:T,phase:k,frac_left:[String(A),String(D)],frac_right:[String(B),String(D)],smallest_omitted_offsets:-L-1,forbidden_finite_pairs:excluded,raw_pairs_in_interval:inside,full_linear_strips:rows,full_squared_strips:columns,exhaustive_strip_indices:covered,auxiliary_guard:true,source_prime_count:cols.length};
}
function extended(c,geo){const gcd=(a,b)=>b?gcd(b,a%b):a;function inv(a,m){let v=0n,w=1n,r=m,t=a;while(t){let q=r/t;[r,t]=[t,r-q*t];[v,w]=[w,v-q*w]}if(r!==1n)throw Error("coprime");return (v%m+m)%m}const mod=(n,m)=>(n%m+m)%m;function fib(n,q){let a=0n,b=1n;for(let i=0;i<n;i++)[a,b]=[b,(a+b)%q];return a}function prime(q){for(let i=2n;i*i<=q;i++)if(q%i===0n)return false;return q>=2n}
let R=BigInt(c.residue),D=BigInt(c.modulus),T=BigInt(c.period);const k0=c.period+geo.phase,x=(s,t,q)=>(fib(s,q)+fib(t,q)**2n)%q;
const seed=(q)=>x(c.seed[0],c.seed[1],q);const markers=[];let search=3n;
for(const item of geo.exhaustive_strip_indices.filter(v=>v[0]==="finite")){const [,i,j]=item,ss=2*k0+i,tt=k0+j;if(ss<2||tt<2)throw Error("negative offset");const list=[];
while(list.length<2){const q=search;search+=2n;if(!prime(q)||D%q===0n)continue;const a=x(ss,tt,q);if(a===seed(q))continue;let u=0n,v=1n,per=0n;do{[u,v]=[v,(u+v)%q];per++}while(u||v!==1n);R+=D*mod((a-R)*inv(D%q,q),q);D*=q;T=T/gcd(T,per)*per;list.push([String(q),String(per),String(a)]);}
markers.push({offsets:[i,j],prime_period_residue:list});}
if(R%BigInt(c.modulus)!==BigInt(c.residue))throw Error("residue refinement");
return{base_scale:k0,refined_period:String(T),refined_phase:String(BigInt(k0)%T),input_residue:String(R),input_modulus:String(D),pairs:markers};}
function checkSeed(c,r){const D=BigInt(r.input_modulus),R=BigInt(r.input_residue);function f(n){let a=0n,b=1n;for(let t=0;t<n;t++)[a,b]=[b,(a+b)%D];return a}function gcd(a,b){return b?gcd(b,a%b):a}const [s,t]=c.seed;if(s<2||t<2||(!(s%3)&&!(t%3))||(1+Number(!!(s%3))+Number(!!(t%3)))%2!==c.parity)throw Error("seed index or parity");const val=(f(s)+f(t)**2n)%D;if(gcd((R-val+D)%D,D)!==1n)throw Error("seed composite support");if(c.primeResidues.some(x=>BigInt(x[0])<=1n))throw Error("trivial divisor");}

const g=verifyPacket(data.cover),r=extended(data.cover,g);if(JSON.stringify(g)!==JSON.stringify(data.geometric)||JSON.stringify(r)!==JSON.stringify(data.refinement))throw Error("replay mismatch");checkSeed(data.cover,r);const v=data.parameters;if(!(100n*BigInt(v.A)<BigInt(v.low)&&v.low<v.high&&v.high<v.B))throw Error("fraction");console.log("Verified even 99-percent window, base CRT, six extra primes and seed.");
