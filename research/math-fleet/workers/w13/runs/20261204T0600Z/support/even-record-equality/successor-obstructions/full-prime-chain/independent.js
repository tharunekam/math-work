'use strict';
const P=[2,3,5,7,11,13,17,19,23], H=[9,5,3,3,3,3,3,3,3], J=[1,2,3,4,5,6,8,9,10,12,16,18,20,24];
const L=720720, prod=x=>x.reduce((a,b)=>a*b,1), mod=(a,m)=>((a%m)+m)%m;
function v(n,p){let a=0; if(n===0)throw Error('zero valuation');while(n%p===0){a++;n/=p;}return a;}
function tau(n){let t=1;for(let d=2;d*d<=n;d++){let e=0;while(n%d===0){n/=d;e++;}t*=e+1;}return t*(n>1?2:1);}
function gcd(a,b){while(b){let t=a%b;a=b;b=t;}return Math.abs(a);}
function inv(a,m){let x=0n,y=1n,b=m;while(a){let q=b/a;[x,y]=[y,x-q*y];[b,a]=[a,b-q*a];}if(b!==1n)throw Error('inverse');return (x%m+m)%m;}
const bp=(b,e,m)=>{let z=1n;b=(b%m+m)%m;while(e){if(e&1n)z=z*b%m;b=b*b%m;e>>=1n;}return z;};
const crt=rs=>{let M=rs.reduce((a,[_,m])=>a*m,1n);return rs.reduce((s,[a,m])=>s+a*(M/m)*inv(M/m,m),0n)%M;};
const rows={};let pureMax=0;
for(let j of J){const ps=P.filter(p=>j%p===0), rr=[];function rec(i,D,t){if(i===ps.length){if(t<=j+2)pureMax=Math.max(pureMax,D);if(2*t>j+2)return;let b=Math.floor((j+2)/t),c=0;if(b===3){c=P.find(p=>D%p!==0&&!Array.from({length:p},(_,x)=>x*x%p).includes(mod(-j*Number(inv(BigInt(D%p),BigInt(p))),p)));if(!c)throw Error('missing square witness');}if(b!==2&&b!==3)throw Error('budget');rr.push([D,t,b,c]);return;}let p=ps[i],lo=v(j,p),hi=lo===v(L,p)?j+1:lo;for(let a=lo;a<=hi;a++)if(t*(a+1)<=j+2)rec(i+1,D*p**a,t*(a+1));}rec(0,1,1);rows[j]=rr;}
// Cartesian product of the five 2-adic, five 3-adic and four 5-adic profiles.
let count=0, passing=0, tieCounts={};for(let a=4;a<=8;a++)for(let [j3,h,w3] of [[0,0,9],[9,3,6],[9,4,2],[18,3,6],[18,4,2]])for(let [j5,w5] of [[0,10],[5,4],[10,4],[20,4]]){
 const core=Object.fromEntries(J.map(j=>[j,j]));core[16]=2**a;if(j3)core[j3]=j3*3**(h-2);if(j5)core[j5]=5*j5;
 const w=2**(8-a)*w3*w5;passing+=w;count++;const t=J.filter(j=>2*tau(core[j])===j+2).join(',');tieCounts[t]=(tieCounts[t]||0)+w;
 const rs=[[BigInt(16+2**a),BigInt(2**(a+1))],j3?[BigInt(j3+3**h),BigInt(3**(h+1))]:[0n,27n],j5?[BigInt(j5+25),125n]:[0n,25n],...P.slice(3).map(p=>[0n,BigInt(p*p)])];let M=rs.reduce((s,[_,m])=>s*m,1n),n=crt(rs)+M;for(let k=1;k<=24;k++){let m=n-BigInt(k),D=1;for(let p of P){let a=0;while(m%BigInt(p)===0n){m/=BigInt(p);a++;}D*=p**a;}if((core[k]&&core[k]!==D)||2*tau(D)>k+2||M%BigInt(D)!==0n||P.some(p=>m%BigInt(p)===0n))throw Error('admissibility');}}
const chain={modulus:512*243*125*7*11*13,pure_max:pureMax,rows,profiles:count,all_lifts:21600,passing_lifts:passing,tie_counts:tieCounts,admissible_24_profiles:count};
const mods=P.map((p,i)=>p**H[i]), M=mods.reduce((a,m)=>a*BigInt(m),1n), cap=2*prod(H.map(h=>h+1));let families=[];
for(let j of [4,6,10,12,18]){let p0=j+1,bs=[],as=[],ns=[];for(let i=0;i<P.length;i++){let p=P[i],m=mods[i],b=0,a=1,n=0;if(p===p0){a=1+p;n=p+p*p;}else if(p===7){while(true){let e=(Number(bp(BigInt(b),7n,BigInt(m)))+p0)%m;if(e%7===0&&![7,14,21].includes(e)){n=e;break;}b++;}}else{while((Number(bp(BigInt(b),7n,BigInt(m)))+p0)%m!==0)b++;}bs.push([BigInt(b),BigInt(m)]);as.push([BigInt(a),BigInt(m)]);ns.push([BigInt(n),BigInt(m)]);}
 let b=crt(bs),A=crt(as),N=crt(ns),E=b**7n+BigInt(p0);if(E%BigInt(L)!==0n||(bp(A,E,M)+E-1n)%M!==N||P.some(p=>A%BigInt(p)===0n))throw Error('modular family');
 let rem=mods.map(m=>Number(N%BigInt(m))),bad=[],mx=0,first=[];for(let k=1;k<=cap;k++){let t=1,D=1;for(let i=0;i<P.length;i++){let p=P[i],r=rem[i]-k,e=0;while(e<H[i]&&r%p===0){r/=p;e++;}t*=e+1;D*=p**e;}if(k<=24)first.push(D);if(2*t>k+2)bad.push(k);if(2*t>mx)mx=2*t;}
 families.push({j,b:String(b),base_class:String(A),endpoint_class:String(N),wheel7_residue:Number(N%343n),first_24_cores:first,all_shift_failures:bad,maximum_paired_bound:mx});}
console.log(JSON.stringify({chain,families:{M:String(M),shifts_checked_per_family:cap,families}}));
