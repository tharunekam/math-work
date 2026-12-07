"use strict";
const ps=[2,3,5,7,11],k=3,N=1<<ps.length;
function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
const rs=[],weights=[],hit=[];for(let m=0;m<N;m++){let a=1n,b=1n,w=1n;ps.forEach((p,i)=>{if(m&(1<<i)){a*=BigInt(p-1);b*=BigInt(p);}else w*=BigInt(p-1);});rs.push([a,b]);weights.push(w);hit.push(6n*b<10n*a&&10n*a<=9n*b);}
const groups=new Map(),raw=new Map();let accepted=0;for(let i=0;i<N;i++)for(let j=0;j<N;j++)for(let l=0;l<N;l++){const ms=[i,j,l],v=ps.map((p,s)=>ms.reduce((t,m)=>t+((m>>s)&1),0)),key=v.join(",");
let a=rs[i][0]*rs[j][0]*rs[l][0],b=rs[i][1]*rs[j][1]*rs[l][1],g=gcd(a,b);const frac=(a/g)+"/"+(b/g),w=weights[i]*weights[j]*weights[l];if(raw.has(frac)&&raw.get(frac)!==key)throw Error("Euler vector collision");raw.set(frac,key);let z=groups.get(key);if(!z){z={v,weight:w,n:0,ok:0};groups.set(key,z);}if(z.weight!==w)throw Error("nonuniform orientation");z.n++;if(hit[i]&&hit[j]&&hit[l]){z.ok++;accepted++;}}
let admissible=0;for(const z of groups.values()){const expected=z.v.reduce((p,s)=>p*([1,3,3,1][s]),1);if(z.n!==expected)throw Error("orientation count");if(z.ok)admissible++;}
const M=10n**40n;
function voidBound(num,den){const an=17n*den,ad=43n*(2n*num-den),yn=an-ad,yd=an+ad;let pn=yn,pd=yd,lo=0n,N=130n;
for(let j=0n;j<N;j++){lo+=2n*M*pn/(pd*(2n*j+1n));pn*=yn*yn;pd*=yd*yd;}
const tail=2n*M*pn*yd*yd/(pd*(2n*N+1n)*(yd*yd-yn*yn))+1n,hi=lo+N+tail;
const amid=M*num/den;return [amid-(hi+1n)/2n-1n,amid-lo/2n+1n];}
const lo=voidBound(563985150090680n,10n**15n),hi=voidBound(563985150090683n,10n**15n),q=voidBound(3n,5n);
if(lo[1]>=0n||hi[0]<=0n||q[0]<=25927n*M/100000n)throw Error("threshold bracket");
console.log(JSON.stringify({primes:ps,replicates:k,assignments:N**k,distinctRationalProducts:raw.size,uniformMultiplicityFibers:groups.size,assignmentsInAllThreeSpatialWindows:accepted,spatiallyAdmissibleMultiplicities:admissible,certifiedVoidThresholdBracket:["0.563985150090680","0.563985150090683"],certifiedVoidAtThreeFifthsExceeds:"0.25927",exact:true},null,2));
