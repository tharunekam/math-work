import {readFileSync} from 'node:fs';
const z=n=>[BigInt(n),0n], add=(x,y)=>[x[0]+y[0],x[1]+y[1]], sub=(x,y)=>[x[0]-y[0],x[1]-y[1]], mul=(x,y)=>[x[0]*y[0]+x[1]*y[1],x[0]*y[1]+x[1]*y[0]+x[1]*y[1]];
const ph=[0n,1n], ip=[-1n,1n], rt=[-1n,2n], zero=z(0), one=z(1);
function powPhi(e){let a=one;for(let j=0;j<Math.abs(e);++j)a=mul(a,e<0?ip:ph);return a;}
function sg(a){return Number(a>0n)-Number(a<0n);}
function sign(x){const a=2n*x[0]+x[1],b=x[1];if(!a)return sg(b);if(!b||sg(a)===sg(b))return sg(a);return sg(a)*sg(a*a-5n*b*b);}
const cmp=(a,b)=>sign(sub(a,b));
const val=(x,axis)=>x===null?zero:axis===0?mul(rt,powPhi(x)):powPhi(2*x);
const upper=powPhi(2);
function verifyPacket(c){const T=c.period;const par=c.parity,k=3,L=12;const D=10000n,A=par===0?1247n:481n,B=par===0?22300n:13810n; // endpoints A/D and B/D
 const pos=(n,m)=>(n%m+m)%m;
 function outside(x,y){if(cmp(mul(z(D),y),z(A))<=0)return true;if(cmp(mul(z(D),x),z(B))>=0)return true;return false;}
 const cols=c.primeResidues.map(([v,T,r])=>{const p=BigInt(v),f=[];let a=0n,b=1n;for(let j=0;j<T;j++){f.push(a);[a,b]=[b,(a+b)%p]}if(a!==0n||b!==1n)throw Error("period");return{p,T,f,r:BigInt(r)}});
 function unit(i,j){const a=i%3!==0,b=j%3!==0;if(!(a||b)||(1+Number(a)+Number(b))%2!==par)return false;for(const p of cols)if((p.f[i%p.T]+p.f[j%p.T]**2n)%p.p===p.r)return false;return true;}
 const ds=val(-L-1,0),dt=val(-L-1,1);
 if(!outside(zero,add(ds,dt))||cmp(mul(z(D),val(5,0)),z(B))<0||cmp(mul(z(D),val(4,1)),z(B))<0)throw Error("tails");
 let inside=0,excluded=0,rows=0,columns=0;const covered=[];
 for(let i=-L;i<=4;i++){const s=pos(2*k+i,T),x=val(i,0);if(!outside(x,add(x,dt))){for(let j=0;j<T;j++)if(unit(s,j))throw Error("unexpected linear tail");rows++;covered.push(["s",s]);}}
 for(let j=-L;j<=3;j++){const t=pos(k+j,T),x=val(j,1);if(!outside(x,add(x,ds))){for(let i=0;i<T;i++)if(unit(i,t))throw Error("unexpected square tail");columns++;covered.push(["t",t]);}}
 for(let i=-L;i<=4;i++)for(let j=-L;j<=3;j++){const x=add(val(i,0),val(j,1));if(!outside(x,x)){inside++;if(unit(pos(2*k+i,T),pos(k+j,T)))throw Error("interior pair");excluded++;}}
 const q=BigInt(c.auxiliaryPrime),f=[];let a=0n,b=1n;for(let i=0;i<c.auxiliaryPeriod;i++){f.push(a);[a,b]=[b,(a+b)%q]}if(a!==0n||b!==1n)throw Error("aux return");
 const rejected=new Set;for(const x of f)for(const y of f)rejected.add(String((x+y*y)%q));
 const R=BigInt(c.residue),M=BigInt(c.modulus);if(R%2n!==BigInt(par)||M%q||R%q!==BigInt(c.auxiliaryResidue))throw Error("crt base");
 for(const col of cols){if(M%col.p||R%col.p!==col.r||rejected.has(String(((R-col.p)%q+q)%q)))throw Error("exceptional prime protection");}
 return {parity:par,index_period:T,phase:k,frac_left:[String(A),String(D)],frac_right:[String(B),String(D)],smallest_omitted_offsets:-L-1,forbidden_finite_pairs:excluded,raw_pairs_in_interval:inside,full_linear_strips:rows,full_squared_strips:columns,exhaustive_strip_indices:covered,auxiliary_guard:true,source_prime_count:cols.length};
}
const packets=JSON.parse(readFileSync(process.argv[2], 'utf8'));
console.log(JSON.stringify(packets.map(verifyPacket),null,2));
