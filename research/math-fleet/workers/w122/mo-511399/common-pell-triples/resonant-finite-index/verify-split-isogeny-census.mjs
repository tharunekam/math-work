import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {pathToFileURL} from 'node:url';
import {resonantParameters} from './verify-h7-two.mjs';
function isogenyTest(abc){
 const [a,b,c]=abc.map(BigInt),r=[-b*c,-a*c,-a*b];
 const root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const q=(x+n/x)/2n;if(q>=x)return x;x=q;}};
 const neighbor=[0,2].map(i=>{const d=(r[i]-r[(i+1)%3])*(r[i]-r[(i+2)%3]),s=root(d);return {root:i,square:s*s===d,floor:String(s)};});
 for(let p=5;p<=431;p+=2){if(Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).some(q=>p%q===0))continue;
   const P=BigInt(p),z=r.map(v=>Number((v%P+P)%P));if(new Set(z).size!==3)continue;
   const sq=new Uint8Array(p);for(let y=0;y<p;y++)sq[y*y%p]++;
   let order=1;for(let x=0;x<p;x++){const n=((x-z[0])*(x-z[1])%p)*(x-z[2])%p;order+=sq[(n+p)%p];}
   const t=p+1-order;if(((t*t-4*p)%3+3)%3===2)return {neighbor,irreducible:{p,order,trace:t}};
 }
 return {neighbor,irreducible:null};
}
function branchProof(h,prime) {
 const mod=n=>(n%prime+prime)%prime,invv=x=>{let r=1,b=mod(x),n=prime-2;for(;n;n>>=1,b=b*b%prime)if(n&1)r=r*b%prime;return r;};
 const tr=a=>{a=a.map(mod);while(a.length&&a.at(-1)===0)a.pop();return a};
 const add=(a,b)=>tr(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0)));
 const sc=(a,r)=>tr(a.map(x=>mod(x*r)));
 const sub=(a,b)=>add(a,sc(b,-1));
 const mul=(a,b)=>{if(!a.length||!b.length)return[];let c=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]=mod(c[i+j]+a[i]*b[j]);return tr(c);};
 const div=(a,b)=>{if(!b.length)throw Error('zero polynomial');let u=a.slice(),q=Array(Math.max(0,a.length-b.length+1)).fill(0),iv=invv(b.at(-1));
    while(u.length>=b.length){let k=u.length-b.length,v=mod(u.at(-1)*iv);q[k]=v;for(let i=0;i<b.length;i++)u[k+i]=mod(u[k+i]-v*b[i]);u=tr(u);}return [tr(q),u];};
 const quo=(a,b)=>{const [q,r]=div(a,b);if(r.length)throw Error('inexact polynomial quotient');return q;};
 const monic=p=>p.length?sc(p,invv(p.at(-1))):[];
 const gcd=(a,b)=>{while(b.length){const r=div(a,b)[1];a=b;b=r;}return monic(a);};
 const derivative=p=>tr(p.slice(1).map((v,i)=>v*(i+1)));
 function odd(f){let g=gcd(f,derivative(f)),w=quo(monic(f),g),res=[1];for(let i=1;w.length>1;i++){const t=gcd(w,g),z=quo(w,t);if(i%2)res=mul(res,z);w=t;g=quo(g,t);}if(g.length>1)throw Error('characteristic divisor');return monic(res);}
 const m=h*h,k=(m-1)/2,g=h*(m-1),n=(h+1)/2;if(prime<=4*h+4||g%prime===0)throw Error('bad modulus');
 const A=sc([-1,0,1],invv(m)),B=sc(add(sc(A,mod(k*k)),[-1]),invv(m)),a=sc(A,mod(g)),b=sc(B,mod(g)),N=add([1],sc(B,mod(2*m)));
 let P=[1],Q=[1];for(let i=0;i<n;i++)[P,Q]=[sub(mul(N,P),mul(a,Q)),sub(mul(N,Q),mul(b,P))];
 const U=quo(sub(mul(P,P),[1]),a),W=add(mul(N,U),mul(P,Q)),C=sc(add(add(a,b),sc(mul(add(N,[1]),W),2)),invv(g));
 if(C.length-1!==2*h)throw Error('generic degree dropped');
 const p=mul(sub(B,A),C),q=mul(B,sub(C,A)),d=sub(q,p),oddLeft=odd(mul(p,q)),oddRight=odd(mul(q,d));
 return {h,prime,Cdegree:C.length-1,leftDegree:mul(p,q).length-1,rightDegree:mul(q,d).length-1,leftOdd:oddLeft.length-1,rightOdd:oddRight.length-1};
}
function rightSquareGapH3(){
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a;};
 const rat=(a,b=1n)=>{if(b<0n){a=-a;b=-b;}const g=gcd(a,b);return [a/g,b/g]};
 const add=(a,b)=>rat(a[0]*b[1]+a[1]*b[0],a[1]*b[1]),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),sub=(a,b)=>add(a,[-b[0],b[1]]);
 const times=(p,c)=>p.map(v=>v*c),sum=(p,q)=>Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0n)+(q[i]||0n)),product=(p,q)=>{let r=Array(p.length+q.length-1).fill(0n);for(let i=0;i<p.length;i++)for(let j=0;j<q.length;j++)r[i+j]+=p[i]*q[j];return r};
 const A=[-46656n,46656n],B=[-129600n,82944n],z=[-208n,64n],C=product(sum(z,[135n]),sum(sum(product(z,z),times(z,135n)),[3888n]));
 const P=[A,B,sum(C,times(A,-1n)),sum(C,times(B,-1n))].reduce(product);
 const root=n=>{if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const t=(x+n/x)/2n;if(t>=x)return x;x=t;}};
 let n=(P.length-1)/2,Q=Array(n+1).fill(null).map(()=>rat(0n));Q[n]=rat(root(P.at(-1)));if(Q[n][0]**2n!==P.at(-1))throw Error('leading');
 for(let k=n-1;k>=0;k--){let s=rat(P[n+k]);for(let j=k+1;j<n;j++)s=sub(s,mul(Q[j],Q[n+k-j]));Q[k]=rat(s[0],2n*Q[n][0]*s[1]);}
 const D=Q.reduce((s,x)=>s/gcd(s,x[1])*x[1],1n),Z=Q.map(x=>D/x[1]*x[0]),R=sum(times(P,D*D),times(product(Z,Z),-1n));
 while(R.length&&R.at(-1)===0n)R.pop();
 const evalAt=(q,x)=>q.reduceRight((t,v)=>t*x+v,0n);
 const shift=(q,x)=>q.reduceRight((p,v)=>sum(product(p,[x,1n]),[v]),[]);
 let bound=0n;
 for(let t=1n;t<=10000000n;t*=2n){let a=shift(R,t*t),b=shift(Z,t*t),sign=a.at(-1)>0n?1n:-1n,c=shift(sum(sum(times(Z,2n),[-1n]),times(R,-sign)),t*t);if(a.every(n=>n*sign>=0n)&&a[0]*sign>0n&&b.every(n=>n>=0n)&&b[0]>0n&&c.every(n=>n>=0n)&&c[0]>0n){bound=t;break;}}
 return {A,B,C,P,D,Z,R,bound};
}
const encode=x=>JSON.stringify(x,(_,v)=>typeof v==='bigint'?String(v):v,2)+'\n';
function verify() {
 const cases=[],branches=[];
 for(let h=3;h<=51;h+=2){
  branches.push(branchProof(h,1009));
  const H=BigInt(h),m=H*H,k=(m-1n)/2n;
  for(let T=1;T<=50000;T++){
   const t=BigInt(T),w=t*t-1n;if(w<=0||w%m)continue;const a=w/m,v=k*k*a-1n;if(v%m)continue;
   const b=v/m;if(b<=a)continue;
   const params={m:Number(m),T,g:Number(H*(m-1n)),A:Number(a),E:Number(b),j:-(h+1)/2}, r=isogenyTest(resonantParameters(params).abc);
   if(r.neighbor.some(v=>v.square)||!r.irreducible)throw Error('unexpected edge');
   cases.push({m:Number(m),T,...r});
  }
 }
 if(cases.length!==1483||branches.some(r=>r.leftOdd!==4*r.h||r.rightOdd!==4*r.h-4))throw Error('coverage');
 const gap=rightSquareGapH3();if(gap.bound!==16384n)throw Error('threshold');
 return {cases,branches,gap};
}
if(import.meta.url===pathToFileURL(process.argv[1]).href){
 const result=verify();
 assert.equal(encode(result),readFileSync(new URL('./split-isogeny-census.json',import.meta.url),'utf8'));
 console.log('1,483 full-split vertices, 25 branch controls, and the h=3 square gap verified.');
}
