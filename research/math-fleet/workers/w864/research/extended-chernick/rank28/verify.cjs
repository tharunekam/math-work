'use strict';
function calculate(rank) {
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a;}
 function fraction(a,b=1n){const g=gcd(a,b);return [a/g,b/g];}
 const minus=(a,b)=>fraction(a[0]*b[1]-b[0]*a[1],a[1]*b[1]);
 const multiply=(a,b)=>fraction(a[0]*b[0],a[1]*b[1]);
 function sqrt(n){if(n<2n)return n;let a=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const b=(a+n/a)/2n;if(b>=a)return a;a=b;}}
 const scale=1n<<BigInt(rank-4),slopes=[6n,12n,...Array.from({length:rank-2},(_,i)=>18n<<BigInt(i))].map(v=>v*scale);
 let F=[1n];for(const slope of slopes){const next=Array(F.length+1).fill(0n);for(let i=0;i<F.length;i++){next[i]+=F[i];next[i+1]+=slope*F[i];}F=next;}F[0]--;
 const d=rank/2,Q=Array(d+1),lead=sqrt(F[rank]);if(lead**2n!==F[rank])throw Error('leading square');
 Q[d]=[lead,1n];
 for(let j=1;j<=d;j++){
   let remaining=fraction(F[rank-j]);for(let i=1;i<j;i++)remaining=minus(remaining,multiply(Q[d-i],Q[d-j+i]));
   Q[d-j]=fraction(remaining[0],2n*lead*remaining[1]);
 }
 const D=Q.reduce((v,t)=>v*t[1]/gcd(v,t[1]),1n),R=Q.map(([v,b])=>v*(D/b)),U=F.map(v=>v*D*D);
 for(let i=0;i<=d;i++)for(let j=0;j<=d;j++)U[i+j]-=R[i]*R[j];
 if(U.slice(d).some(v=>v!==0n))throw Error('residual degree');
 const g=R.slice(1).reduce(gcd,D),r=(R[0]%g+g)%g,dist=r<g-r?r:g-r;
 if(!dist)throw Error('root lattice has zero separation');
 const sum=a=>a.reduce((v,z)=>v+abs(z),0n);
 const T=[2n,2n*sum(R.slice(0,-1))/R[d]+2n,2n*sum(U)/(R[d]*dist)+2n].reduce((x,y)=>x>y?x:y);
 const moduli=[256,243,5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173,181,193,197,229,233,241,257,269,277];
 const rows=[];
 for(let alpha=0;alpha<4;alpha++)for(let beta=0;beta<4;beta++){
   const s=2n**BigInt(alpha)*3n**BigInt(beta),top=sqrt(sqrt((T-1n)/s));
   const tables=moduli.map(p=>{
     const m=BigInt(p),sm=Number(s%m),J=F.slice(1).map(v=>Number(v%m)),quartic=new Uint8Array(p),allow=new Uint8Array(p);
     const fourth=v=>((v*v%p)**2)%p;
     for(let y=0;y<p;y++)quartic[fourth(y)]=1;
     for(let z=0;z<p;z++){const t=sm*fourth(z)%p;let v=0;for(let i=J.length-1;i>=0;i--)v=(v*t+J[i])%p;allow[z]=quartic[v*sm%p];}
     return{p,allow,size:allow.reduce((a,b)=>a+b,0)};
   }).sort((a,b)=>a.size/a.p-b.size/b.p);
   const zero=tables.find(t=>!t.size);if(zero){rows.push({s:String(s),top:String(top),obstruction:zero.p});continue;}
   const local=[];let forced=1n;
   function prime(n){if(n%2===0)return false;for(let i=3;i*i<=n;i+=2)if(n%i===0)return false;return true;}
   for(let p=3;p<=2400;p+=2){
     if(!prime(p))continue;
     const mod=BigInt(p),sm=Number(s%mod),ss=slopes.map(c=>Number(c%mod));
     const quart=new Uint8Array(p),allow=new Uint8Array(p),J=F.slice(1).map(c=>Number(c%mod));
     for(let v=0;v<p;v++)quart[((v*v%p)**2)%p]=1;
     for(let a=0;a<p;a++){const z=((a*a%p)**2)%p,t=sm*z%p;
       if(p%8!==1&&ss.some(c=>(c*t+1)%p===0))continue;
       let j=0;for(let k=J.length-1;k>=0;k--)j=(j*t+J[k])%p;
       if(quart[sm*j%p])allow[a]=1;
     }
     const count=allow.reduce((v,b)=>v+b,0);
     local.push({p,count,allow});
     if(count===1&&allow[0]===1)forced*=mod;
   }
   const forcedPrimes=local.filter(x=>x.count===1&&x.allow[0]===1).map(x=>x.p);
   const quotient=top/forced;
   if(quotient>BigInt(Number.MAX_SAFE_INTEGER))throw Error('inexact reduced domain');
   const limit=Number(quotient);
   const tests=local.filter(t=>!forcedPrimes.includes(t.p)&&t.count<t.p).map(t=>{
     const stride=Number(forced%BigInt(t.p));
     return {...t,allow:Uint8Array.from(t.allow,(_,i)=>t.allow[(i*stride)%t.p])};
   });
   const groupA=[181,229,43,59,7],groupB=[269,101,157,23];
   function makeWheel(primes){
     let modulus=1,words=[0];
     for(const p of primes){
       const test=tests.find(t=>t.p===p);
       if(!test)throw Error('wheel contains unused prime');
       const next=[];for(const r of words)for(let j=0;j<p;j++){
         const k=r+j*modulus;if(test.allow[k%p])next.push(k);
       }
       words=next;modulus*=p;
     }
     return {words,modulus};
   }
   const A=makeWheel(groupA),B=makeWheel(groupB);
   function inverse(a,m){let r=BigInt(a),s=BigInt(m),v=1n,w=0n;
     while(s){const q=r/s;[r,s]=[s,r-q*s];[v,w]=[w,v-q*w];}
     if(r!==1n)throw Error('wheel moduli must be coprime');
     return Number((v%BigInt(m)+BigInt(m))%BigInt(m));
   }
   const inv=inverse(A.modulus,B.modulus),split=32768;
   if(Math.max(A.modulus,B.modulus)/split*B.modulus>Number.MAX_SAFE_INTEGER||
       2*split*B.modulus>Number.MAX_SAFE_INTEGER)throw Error('inexact modular product');
   const lift=v=>{const lo=v%split,hi=(v-lo)/split;
     return ((hi*inv%B.modulus)*split+lo*inv)%B.modulus;};
   const right=Uint32Array.from(B.words,lift);
   if(B.modulus>2**32)throw Error('right modulus too large');
   right.sort();
   if(limit/A.modulus>=B.modulus)throw Error('cyclic window longer than period');
   const rest=tests.filter(t=>!groupA.includes(t.p)&&!groupB.includes(t.p)).sort((a,b)=>a.count/a.p-b.count/b.p);
   let examined=0;const survivors=[],quartics=[];
   function lowerBound(x){let i=0,j=right.length;while(i<j){const k=(i+j)>>>1;if(right[k]<x)i=k+1;else j=k;}return i;}
   function visit(r,base,lo,hi,wrap){
     for(let i=lowerBound(lo);i<right.length&&right[i]<=hi;i++){
       const k=right[i]+wrap-base,y=r+k*A.modulus;
       if(y===0)continue;
       if(y<0||y>limit)throw Error('CRT range');
       examined++;
       let pass=true;for(const tbl of rest)if(!tbl.allow[y%tbl.p]){pass=false;break;}
       if(!pass)continue;
       const x=BigInt(y)*forced,t=s*x**4n,val=F.reduceRight((a,c)=>a*t+c,0n),root=sqrt(sqrt(val));
       survivors.push(String(x));if(root**4n===val)quartics.push([String(x),String(root)]);
     }
   }
   for(const r of A.words){if(r>limit)continue;const base=lift(r),last=base+Math.floor((limit-r)/A.modulus);
     visit(r,base,base,Math.min(last,B.modulus-1),0);
     if(last>=B.modulus)visit(r,base,0,last-B.modulus,B.modulus);
   }
   rows.push({s:String(s),top:String(top),forcedPrimes,forced:String(forced),quotient:String(quotient),
     groupA,groupB,modulusA:A.modulus,modulusB:B.modulus,classesA:A.words.length,classesB:right.length,
     examined,survivors,quartics});

 }
 return {rank,scale:String(scale),D:String(D),g:String(g),distance:String(dist),tailStarts:String(T),P:F.map(String),R:R.map(String),U:U.slice(0,d).map(String),rows};
}
module.exports = {calculate};
if (require.main === module) {
  const actual = calculate(28);
  require('node:assert/strict').deepEqual(actual, require('./verified.json'));
  console.log(JSON.stringify(actual));
}
