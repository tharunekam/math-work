// Run: node gcd-rich-masks.js
function richMasks(){
 const norm=([x,y])=>x*x+y*y,mul=([x,y],[a,b])=>[x*a-y*b,x*b+y*a],conj=([x,y])=>[x,-y],abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
 const sieve=new Uint8Array(40000);sieve.fill(1);sieve[0]=sieve[1]=0;for(let p=2;p*p<sieve.length;p++)if(sieve[p])for(let j=p*p;j<sieve.length;j+=p)sieve[j]=0;
 const split=p=>{for(let x=1;x*x<p;x++){let y=Math.floor(Math.sqrt(p-x*x));if(x*x+y*y===p)return [BigInt(x),BigInt(y)]}throw Error("no Gaussian prime")};
 const experiments=[];for(const [k,r,starts] of [[2,3,[100,700,5000]],[2,5,[300,1500,8000]],[3,4,[200,1000,6000]],[4,4,[500,2500,14000]],[5,5,[300,1500,8000]]]){
 let groups=Array.from({length:k},()=>[1n,0n]),alloc=[],P=1n;
 for(let lo of starts){let j=0;for(let p=lo;p<2*lo;p++)if(sieve[p]&&p%4===1){let i=j++%k,g=split(p);groups[i]=mul(groups[i],g);P*=BigInt(p);alloc.push({p,i,lo})}if(j<k)throw Error("insufficient block")}
 let w=groups.reduce(mul),q=norm(w);if(q!==P||gcd(...w)!==1n||abs(w[0]+w[1])%2n!==1n)throw Error("bad primitive w");
 const A=[],B=[];for(let i=0;i<k;i++)for(let j=0;j<r;j++){let a=[BigInt(j+1),BigInt(j%2)],b=[BigInt(j+1),BigInt((j+1)%3)];A.push({i,z:mul(groups[i],a)});B.push({i,z:mul(conj(groups[i]),b)})}
 const AA=A.map(a=>mul(conj(w),a.z)),BB=B.map(b=>mul(w,b.z));
 if(new Set(AA.map(String)).size!==k*r||new Set(BB.map(String)).size!==k*r||AA.some(a=>BB.some(b=>String(a)===String(b))))throw Error("actual overlaps");
 const Q=AA.map(([x,y])=>BB.map(([a,b])=>(x-a)**2n+(y-b)**2n)),flat=Q.flat(),G=flat.reduce(gcd),K=new Set(flat.map(String)).size;
 let tests=0,blockCovered=0,maxVal=0;const covers=new Set();
 for(const {p,i,lo} of alloc){let q=BigInt(p);for(let a=0;a<A.length;a++)for(let b=0;b<B.length;b++){let pred=A[a].i===i||B[b].i===i;let real=Q[a][b]%q===0n;if(pred!==real)throw Error("valuation criterion");tests++;if(real)covers.add([lo,a,b].join(","));if(A[a].i===i&&B[b].i===i&&Q[a][b]%(q*q)!==0n)throw Error("square valuation")}}
 if(covers.size!==starts.length*k*k*r*r)throw Error("missing block");
 let H=[...AA,...BB].flat().map(abs).reduce((a,b)=>a>b?a:b),power=0;while(H*10n<P){H*=10n;power++}
 // Compute actual pinned palette sizes and the small diameter obstruction without gcd computation.
 let D2=B.reduce((m,b)=>B.reduce((m,c)=>{let d=norm([b.z[0]-c.z[0],b.z[1]-c.z[1]]);return d>m?d:m},m),0n);
 let injectiveBySize=0;for(let a=0;a<A.length;a++){// gcd(w,a)=group exactly since all primes exceed template norms
 if(P/norm(groups[A[a].i])>D2){injectiveBySize++;if(new Set(Q[a].map(String)).size!==B.length)throw Error("injective theorem")}}
 experiments.push({k,r,n:k*r,starts,assigned:alloc.length,pairs:flat.length,pairPrimeTests:tests,pairBlocks:covers.size,actualK:K,gcd:String(G),relativeHeightPower:power,periodDigits:String(P).length,injectiveBySize,minPin:Math.min(...Q.map(row=>new Set(row.map(String)).size)),maxPin:Math.max(...Q.map(row=>new Set(row.map(String)).size))});
 }
 return experiments;
}
console.log(JSON.stringify(richMasks(),null,2));
