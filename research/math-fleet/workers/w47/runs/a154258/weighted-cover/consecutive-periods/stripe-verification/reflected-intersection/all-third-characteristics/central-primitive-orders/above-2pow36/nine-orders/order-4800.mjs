function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}

function bigSlice(p,T,k){const P=BigInt(p),gcd=(a,b)=>b?gcd(b,a%b):a,O=T/gcd(T,12),B=O&-O,K=O/B,J=Math.max(1,B/2),F=[0n,1n];while(F.length<12*O+12)F.push((F.at(-1)+F.at(-2))%P);
let best=0;for(const[h,g]of phases(k)){const xs=Array.from({length:O},(_,i)=>F[2*h+12*i]),ys=Array.from({length:O},(_,j)=>F[2*g+12*j]**2n%P);if(B>1)for(let i=0;i<O;i++)if(ys[i]!==ys[(i+J*K)%O])throw Error('square period');for(let a=0;a<B;a++)for(let b=0;b<J;b++){const c=new Map;for(let i=a;i<O;i+=B)for(let j=b;j<J*K;j+=J){let v=xs[i]+ys[j];if(v>=P)v-=P;let s=(c.get(v)??0)+1;c.set(v,s);best=Math.max(best,s);}}}return [p,T,B,J,K,k,best];}
function L(n){let a=0n,b=1n;for(let j=0;j<n;j++)[a,b]=[b,a+b];return 2n*b-a;}
const ps=["4801","434353132447792437313298765453570531365913726307826738327056001","27096618456036920128682868938465398341403509562400553901610581411201"];const q=L(1200)*L(80),r=L(400)*L(240);if(ps.reduce((v,p)=>v*BigInt(p),r)!==q)throw Error('primitive factorization');for(const p of ps)for(const k of [0,1])console.log(JSON.stringify(bigSlice(p,4800,k)));
