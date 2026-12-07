'use strict';
// Standalone Node verification of conditional second-word fibers and area bounds.
const pop=(x)=>x.toString(2).split("1").length-1;
function area(x,b){let s=0;for(let i=0;x;i++,x>>=1)if(x&1)s+=b+i;return s;}
function spread(x){let n=0;for(let v=1;x;x>>=1,v*=4)if(x&1)n+=v;return n;}
function F(x){return -3*x*x-6*spread(x)+spread(3*x);}
function check(){
let words=0,prefixes=0,tests=0,peak=0,monoCases=0;
for(let R=3;R<=12;R++){const M=2**R,mask=M-1;
for(let x=1;x<M;x+=2){const y=3*x&mask,z=(F(x)+Math.floor(3*x/M))&mask;
const deficit=area(x,R)-area(y,R);
if(4*deficit>3*R*R+3*R+2)throw Error("global area"); words++;
if(z===0&&R>=5&&x!==7)throw Error("zero word");
if(z>0 && (z&(z-1))===0){
const e=Math.log2(z);
if(e>=6&&2*e-2>=R){
if((x&31)!==7||pop(y)<pop(x)||area(y,R)<area(x,R))throw Error("singleton high word");
monoCases++;}}
}
for(let h=2;h<R;h++){let N=2**h,L=R-h;for(let p=1;p<N;p+=2){
let seen=new Uint16Array(2**(L-1));let perms=new Uint8Array(2**L);
const low=area(p,R)-area((3*p)&(N-1),R);
const bound=R*h+h*(h-1)/2+h+R+1;
if(2*low>bound)throw Error("low hole bound");
for(let t=0;t<2**L;t++){const x=p+N*t, y=3*x&mask,z=(F(x)+Math.floor(3*x/M))&mask;
const u=y>>h, v=z>>(h+1);perms[u]++;seen[v]++;tests++;}
if(perms.some(i=>i!==1)||seen.some(i=>i!==2))throw Error("fiber");
peak=Math.max(peak,...seen);prefixes++;
const mu=Array.from({length:L-1},(_,i)=>2*R+h+1+i).reduce((a,b)=>a+b,0)/2;
if(4*mu!==5*R*R-4*R*h-h*h-5*R-h)throw Error("mu exact");
}}}
return {Rmin:3,Rmax:12,words,prefixes,completionTests:tests,maximumFiberSeen:peak,highSingletonCases:monoCases};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(check(),null,2));
