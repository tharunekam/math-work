// Exact parity-sharpness construction; research only, n=2, no block coverage claim.
function sharpness(){
const mod=(a,p)=>(a%p+p)%p,abs=x=>x<0n?-x:x;
function gcd(a,b){a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}
function inv(a,m){let [r,s,u,v]=[m,mod(a,m),0n,1n];while(s){const k=r/s;[r,s]=[s,r-k*s];[u,v]=[v,u-k*v]}if(r!==1n)throw Error('not invertible');return mod(u,m)}
const N=([x,y])=>x*x+y*y,D=([x,y],[u,v])=>N([x-u,y-v]);
const prime=p=>p>=2&&Array.from({length:Math.floor(Math.sqrt(p))-1},(_,i)=>i+2).every(d=>p%d);
const ps=[];for(let p=5;p<=5000;p+=4)if(prime(p))ps.push(p);
function root(p){for(let t=1;t<p;t++)if((t*t+1)%p===0)return BigInt(t);throw Error('split')}
function crt(P){const q=P.reduce((v,p)=>v*BigInt(p),1n);let t=0n;for(const p0 of P){const p=BigInt(p0),m=q/p;t+=root(p0)*m*inv(m,p)}return [q,mod(t,q)]}
const sets=ps.map(p=>[p]);for(let i=0;i<30;i++)for(let j=i+1;j<30;j++)sets.push([ps[i],ps[j]]);
for(let i=0;i<100;i++)sets.push([ps[i],ps[i+100],ps[i+200]]);
sets.push([5,13,17,29,37,1009,1013,1021,1033,1049]);
let checks=0,largest=0n,examples=[];
for(const P of sets){
 const [q,t]=crt(P),s=mod(2n*t*inv(t-1n,q),q);
 const A=[[1n,t],[1n+q,t-q]],B=[[1n-s,t-q+s],[1n-s+q,t+s]];
 if(new Set([...A,...B].map(z=>z.join(','))).size!==4||[...A,...B].some(z=>N(z)%q||gcd(q,gcd(...z))!==1n))throw Error('norm/disjoint');
 const k0=s*s+(q-s)**2n,k1=(s+q)**2n+s*s,K=new Set();
 for(let i=0;i<2;i++)for(const b of B){const k=D(A[i],b);if(k!==(i?k1:k0)||gcd(k,q)!==1n)throw Error('actual label');K.add(k);checks++}
 if(K.size!==2||gcd(k0,k1)!==1n||D(B[0],B[1])!==2n*q*q)throw Error('sharp');
 if(q>largest)largest=q;
 if(P.length>1&&examples.length<3||P.length===10)examples.push({P,q:String(q),t:String(t),s:String(s),A:A.map(z=>z.map(String)),B:B.map(z=>z.map(String)),palette:[String(k0),String(k1)]});
}
return {splitPrimes:ps.length,moduli:sets.length,completeMixedPairs:checks,largestModulus:String(largest),examples};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(sharpness(),null,2));
