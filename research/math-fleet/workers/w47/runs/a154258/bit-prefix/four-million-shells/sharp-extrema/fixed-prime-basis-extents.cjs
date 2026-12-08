function smallPrimeBasis(cap,N,width=250000){
 const prime=new Uint8Array(cap+1);prime.fill(1,3);for(let i=4;i<=cap;i+=2)prime[i]=0;for(let p=3;p*p<=cap;p+=2)if(prime[p])for(let x=p*p;x<=cap;x+=2*p)prime[x]=0;
 const bytes=new Uint8Array(Math.ceil((cap+1)/8));for(let i=3;i<=cap;i+=2)if(prime[i])bytes[i>>3]|=1<<(i&7);const hex=Array.from(bytes).reverse().map(c=>c.toString(16).padStart(2,"0")).join("");const P=BigInt("0x"+hex);
 const fib=[0,1];while(fib.at(-1)<N)fib.push(fib.at(-1)+fib.at(-2));const words=new Map;for(let i=2;i<fib.length;i++)for(let j=2;fib[i]+fib[j]**2<=N;j++)if(fib[i]%2||fib[j]%2){const u=fib[i]+fib[j]**2;if(!words.has(u))words.set(u,[u,i,j])}
 const rows=[...words.values()].sort((a,b)=>a[0]-b[0]),first=Array(4).fill(null),prefix=[],hits=[];let zero=0;
 const pop=n=>{const str=n.toString(16);let count=0;for(let i=0;i<str.length;i++)count+=[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4][parseInt(str[i],16)];return count};
 for(let lo=0;lo<=N;lo+=width){const wid=Math.min(width,N+1-lo),M=(1n<<BigInt(wid))-1n;let a=0n,b=0n,c=0n,d=0n;
 for(const [u]of rows){if(u>lo+wid-1)break;if(u+cap<lo)continue;const sh=u-lo;const T=(sh>=0?P<<BigInt(sh):P>>BigInt(-sh))&M;d|=c&T;c|=b&T;b|=a&T;a|=T}
 const masks=[a,b,c,d],threshold=[5,7,12,136932];for(let i=0;i<4;i++){const off=Math.max(0,threshold[i]-lo);if(first[i]!==null||off>=wid)continue;const missing=(M^masks[i])&~((1n<<BigInt(off))-1n);if(missing)first[i]=lo+(missing&(-missing)).toString(2).length-1}
 const num=pop(M^a);zero+=num;prefix.push([lo,wid,num]);if(num&&hits.length<120){let v=(M^a)&~((1n<<BigInt(Math.max(0,5-lo)))-1n);while(v&&hits.length<120){const t=v&(-v);hits.push(lo+t.toString(2).length-1);v^=t}}}
 return{cap,N,first_failure_at_least_1_2_3_4:first,uncovered_including_0_to_4:zero,first_uncovered:hits,segments:prefix,distinct_eligible_shifts:rows.length}}
if(require.main===module) console.log(JSON.stringify(smallPrimeBasis(Number(process.argv[2]),Number(process.argv[3])),null,2));
