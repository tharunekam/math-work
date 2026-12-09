function optimize(){
 const blocks=[[5n,13n,17n,29n,37n],[1009n,1013n,1021n,1033n,1049n]],P=blocks.flat(),q=P.reduce((a,b)=>a*b,1n),gcd=(a,b)=>b?gcd(b,a%b):a;
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([x,y])=>x*x+y*y,key=z=>z.join(","),diff=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]);
 const spl=p=>{for(let x=1n;x*x<p;x++)for(let y=1n;y*y+x*x<=p;y++)if(x*x+y*y===p)return[x,y];throw Error("split")};
 for(const p of P)for(let d=2n;d*d<=p;d++)if(p%d===0n)throw Error("prime");
 const G=P.map(spl),om=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)om.push([i,j]);
 let types=[];for(let i=0;i<10;i++)for(let j=0;j<10;j++)types.push([i,j]);
 const generate=(idx,w,side,quota)=>{let [i,j]=types[idx],fulls=[om[i],om[j]],Z=1n,g=[1n,0n],slots=[];for(let k=0;k<10;k++){let b=Math.floor(k/5),s=k%5,f=!fulls[b].includes(s),sign=(w>>b)&1;let [a,c]=G[k];g=mul(g,f?[P[k],0n]:[a,sign?-c:c]);slots.push(f?2:sign);if(f)Z*=P[k]}
 let pts=[];for(let u=-7;u<=7;u++)for(let v=-7;v<=7;v++){if(u===0&&v===0||((u+v)%2+2)%2!==side)continue;let z=mul(g,[BigInt(u),BigInt(v)]);let ok=true;for(let k=0;k<10;k++){let isFull=z[0]%P[k]===0n&&z[1]%P[k]===0n;if(isFull!==(slots[k]===2))ok=false}if(ok)pts.push(z)}
 pts.sort((a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:1);if(pts.length<quota)throw Error("quota");return{pts:pts.slice(0,quota),slots,Z,w,idx}};
 const encode=groups=>groups.map(t=>({idx:t.idx,w:t.w,slots:t.slots,Z:String(t.Z),pts:t.pts.map(z=>z.map(String))}));
 const flatten=groups=>groups.flatMap(t=>t.pts);
 const stats=(A,B)=>{const a=flatten(A),b=flatten(B),pal=new Map(),seen=new Set(),rads=[...a,...b].map(norm);let Gcd=0n,shared=0,minA=b.length,minB=a.length,maxPin=0,maxNorm=0n;for(const z of [...a,...b]){if(seen.has(key(z)))throw Error("duplicate");seen.add(key(z));if(norm(z)%q)throw Error("norm")}
 for(const n of rads)if(n>maxNorm)maxNorm=n;let br=Array.from({length:b.length},()=>new Map());
 for(let i=0;i<a.length;i++){let r=new Map();for(let j=0;j<b.length;j++){let k=diff(a[i],b[j]);Gcd=gcd(Gcd,k);pal.set(k,(pal.get(k)||0)+1);r.set(k,(r.get(k)||0)+1);br[j].set(k,(br[j].get(k)||0)+1);let J=gcd(A[Math.floor(i/A[0].pts.length)].Z,B[Math.floor(j/B[0].pts.length)].Z);if(blocks.every(bl=>bl.some(p=>J%p===0n&&k%(p*p)===0n)))shared++;else throw Error("not shared square")}minA=Math.min(minA,r.size);for(const v of r.values())maxPin=Math.max(maxPin,v)}
 for(const r of br){minB=Math.min(minB,r.size);for(const v of r.values())maxPin=Math.max(maxPin,v)}
 return {K:pal.size,gcd:String(Gcd),shared,minA,minB,maxPin,physicalRadiusOverPeriod:Math.sqrt(Number(maxNorm))/Number(q),T:String(maxNorm/q),pal}};
 const balance=(A)=>{for(let p=0;p<10;p++){let c=[0,0,0];for(const t of A)c[t.slots[p]]++;if(c[0]<6||c[1]<6)return false}return true};
 let results=[];
 for(let quota of [1,2,4]){
 let C=Array.from({length:2},(_,side)=>types.map((_,i)=>Array.from({length:4},(_,w)=>generate(i,w,side,quota))));
 let A=C[0].map((r,i)=>r[((Math.floor(i/10)+i%10)&1)|(((Math.floor(i/10)+2*(i%10)+Math.floor(i/10)%3)&1)<<1)]);
 let B=C[1].map((r,i)=>r[((Math.floor(i/10)+i%10+1)&1)|(((2*Math.floor(i/10)+i%10+Math.floor(i/10)%3)&1)<<1)]);
 if(!balance(A)||!balance(B))throw Error("initial balance");
 let initial=stats(A,B),freq=initial.pal,attempts=0,accepted=0,trace=[freq.size],baseline=[encode(A),encode(B)];
 const apply=(group,other,sign)=>{for(const z of group.pts)for(const w of other){let k=diff(z,w),v=(freq.get(k)||0)+sign;if(v<0)throw Error("negative");if(v===0)freq.delete(k);else freq.set(k,v)}};
 for(let sweep=0;sweep<2;sweep++)for(let side=0;side<2;side++){let groups=side===0?A:B,other=flatten(side===0?B:A);
 for(let j=0;j<100;j++){let i=(37*j+13*sweep+17*side)%100,old=groups[i],best=old,bestK=freq.size;apply(old,other,-1);
 for(const t of C[side][i]){if(t.w===old.w)continue;groups[i]=t;if(!balance(groups))continue;attempts++;apply(t,other,1);if(freq.size<bestK){bestK=freq.size;best=t}apply(t,other,-1)}groups[i]=best;apply(best,other,1);if(best!==old){accepted++;trace.push(freq.size)}if(freq.size!==bestK)throw Error("delta")}}
 let final=stats(A,B);if(final.K!==freq.size||final.gcd!=="1")throw Error("final check");
 for(const [k,v] of final.pal)if(freq.get(k)!==v)throw Error("frequency replay");
 delete initial.pal;delete final.pal;results.push({n:quota*100,quota,initial,final,attempts,accepted,trace,baseline,optimized:[encode(A),encode(B)]});
 }
 return{primes:P.map(String),factors:G.map(z=>z.map(String)),q:String(q),results}
}
console.log(JSON.stringify(optimize(),null,2));
