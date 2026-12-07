function pc(x){x-=((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4))&0x0f0f0f0f)*0x01010101)>>>24;}
function fib(p,n){const f=[0,1];while(f.length<n)f.push((f.at(-1)+f.at(-2))%p);return f;}
function phases(k){const a=[];for(let h=0;h<6;h++)for(let g=0;g<6;g++)if((h%3||g%3)&&Number(h%3!==0&&g%3!==0)===k)a.push([h,g]);return a;}

function fastSlice(p,T,k){const P=BigInt(p),gcd=(a,b)=>b?gcd(b,a%b):a,O=T/gcd(T,12),B=O&-O,K=O/B,J=Math.max(1,B/2),F=[0n,1n];
 while(F.length<12*O+12)F.push((F.at(-1)+F.at(-2))%P);
 let best=0;for(const [h,g]of phases(k)){const xs=Array.from({length:O},(_,i)=>Number(F[2*h+12*i])),ys=Array.from({length:O},(_,i)=>Number(F[2*g+12*i]**2n%P));
 if(B>1)for(let i=0;i<O;i++)if(ys[i]!==ys[(i+J*K)%O])throw Error('square period');
 for(let a=0;a<B;a++)for(let b=0;b<J;b++){const c=p<1000000?new Uint16Array(p):new Map;for(let i=a;i<O;i+=B)for(let j=b;j<J*K;j+=J){let v=xs[i]+ys[j];if(v>=p)v-=p;let n;if(c instanceof Map){n=(c.get(v)??0)+1;c.set(v,n);}else n=++c[v];best=Math.max(best,n);}}}return [p,T,B,J,K,k,best];}

const rows=[];for (const [p,T] of [[8641,720],[1801,1800],[81647,7776],[9721,9720],[77761,25920],[11128427,216],[10783342081,360]])for(const k of [0,1])rows.push(fastSlice(p,T,k)); console.log(JSON.stringify(rows));
