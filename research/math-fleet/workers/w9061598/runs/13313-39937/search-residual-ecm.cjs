'use strict';
function ecm(N,begin,end,B){
const t0=Date.now(),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a}, mod=(a)=>{let v=a%N;return v<0n?v+N:v};
function invert(a){let t=0n,nt=1n,r=N,nr=mod(a);while(nr){let q=r/nr;[r,nr]=[nr,r-q*nr];[t,nt]=[nt,t-q*nt]}return[r,mod(t)]}
let sieve=new Uint8Array(B+1),powers=[];for(let p=2;p<=B;p++){if(sieve[p])continue;for(let k=p*p;k<=B;k+=p)sieve[k]=1;let d=p;while(d*p<=B)d*=p;powers.push(d)}
const fac=[],details=[];for(let sig=begin;sig<end;sig++){let s=BigInt(sig),u=mod(s*s-5n),v=4n*s,uu=mod(u*u),X=mod(uu*u),Z=mod(v*v*v);let [dn,inv]=invert(16n*X*v);if(dn>1n){if(dn!==N)fac.push(dn.toString());details.push([sig,'denominator',dn.toString()]);continue}
const A=mod(mod((v-u)**3n)*mod(3n*u+v)*inv);
const dbl=(P)=>{let [x,z]=P,a=mod((x+z)*(x+z)),b=mod((x-z)*(x-z)),e=mod(a-b);return [mod(a*b),mod(e*mod(b+A*e))]};
const add=(P,Q,D)=>{let [x,z]=P,[y,w]=Q,da=mod((y-w)*(x+z)),cb=mod((y+w)*(x-z)),v1=mod((da+cb)*(da+cb)),v2=mod((da-cb)*(da-cb));return[mod(D[1]*v1),mod(D[0]*v2)]};
function mul(P,k){let p=P,q=dbl(P),bits=k.toString(2).slice(1);for(let b of bits){if(b==='1'){p=add(p,q,P);q=dbl(q)}else{q=add(p,q,P);p=dbl(p)}}return p}
let P=[X,Z],last=1n;for(let j=0;j<powers.length;j++){P=mul(P,powers[j]);if(j%128===127||j+1===powers.length){let g=gcd(P[1],N);if(g>1n){if(g<N)fac.push(g.toString());details.push([sig,j,g===N?'whole-modulus':g.toString()]);break}last=P[1]}}
if(fac.length)break}
return{begin,end,B,curvesReached:details.length?null:end-begin,issues:details,factors:fac,millis:Date.now()-t0}}

const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
const begin=Number(process.argv[2]),end=Number(process.argv[3]),bound=Number(process.argv[4]);
if(![begin,end,bound].every(Number.isSafeInteger)||begin<6||end<=begin||bound<2)throw Error('usage: node search-residual-ecm.cjs first end-exclusive B1');
console.log(JSON.stringify(ecm(C,begin,end,bound)));
