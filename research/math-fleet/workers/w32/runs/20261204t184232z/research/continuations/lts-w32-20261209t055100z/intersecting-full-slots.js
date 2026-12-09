function experiment(){
 const blocks=[[1009n,1013n,1021n],[10009n,10037n,10061n]], primes=blocks.flat(), q=primes.reduce((a,b)=>a*b,1n);
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], norm=([a,b])=>a*a+b*b, abs=x=>x<0n?-x:x;
 const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
 const split=p=>{for(let x=1n;x*x<p;x++)for(let y=1n;x*x+y*y<=p;y++)if(x*x+y*y===p)return [x,y];throw Error("not split")};
 for(const p of primes)for(let d=2n;d*d<=p;d++)if(p%d===0n)throw Error("not prime");
 const factors=primes.map(split), types=(mode)=>{let ts=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let w=0;w<4;w++){let gen=[1n,0n],Z=1n;let slots=[];for(let s=0;s<6;s++){let idx=s%3,block=Math.floor(s/3),sel=block?j:i,full=mode==="double"?idx!==sel:idx===sel;let sign=(w>>block)&1;slots.push(full?2:sign);let [a,b]=factors[s];gen=mul(gen,full?[primes[s],0n]:[a,sign?-b:b]);if(full)Z*=primes[s]}ts.push({gen,Z,slots})}return ts};
 const key=([x,y])=>x+","+y;
 const make=(mode,quota,side)=>{let pts=[],seen=new Set();let ts=types(mode);for(let t=0;t<ts.length;t++){let ty=ts[t],cand=[];for(let x=-8;x<=8;x++)for(let y=-8;y<=8;y++){if(x===0&&y===0)continue; if(((x+y)%2+2)%2!==side)continue;let z=mul(ty.gen,[BigInt(x),BigInt(y)]);cand.push(z)}cand.sort((a,b)=>norm(a)<norm(b)?-1:norm(a)>norm(b)?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:1);let selected=0;for(let z of cand){if(seen.has(key(z)))continue;let exact=true;for(let i=0;i<6;i++){const p=primes[i],full=z[0]%p===0n&&z[1]%p===0n;if(full!==(ty.slots[i]===2))exact=false}if(!exact)continue;seen.add(key(z));pts.push({z,t,Z:ty.Z,slots:ty.slots});if(++selected===quota)break}if(selected!==quota)throw Error("quota")}return pts};
 let results=[];
 for(let quota of [2,4,8])for(let mode of ["single","double"]){
 const A=make(mode,quota,0),B=make(mode,quota,1),K=new Set(), labelGcd=0n;let G=labelGcd,minPin=B.length,maxFiber=0,sharedBoth=0,coverage=0,low=0,maxNorm=0n,normalizedCheck=0,typed=new Map(),conflicts=new Set(),T=1n;
 for(let a of [...A,...B]){let n=norm(a.z);if(n>maxNorm)maxNorm=n; if(n%q)throw Error("radial");if(n/q>T)T=n/q}
 let bkeys=new Set(B.map(b=>key(b.z)));if(A.some(a=>bkeys.has(key(a.z))))throw Error("disjoint");
 for(const a of A){let pin=new Map();for(const b of B){const k=norm([a.z[0]-b.z[0],a.z[1]-b.z[1]]);K.add(k);G=gcd(G,k);pin.set(k,(pin.get(k)||0)+1);let J=gcd(a.Z,b.Z),U=a.Z*b.Z/J,e=q/gcd(q,k),h=k*e/q;
 if(h%J)throw Error("J");let et=1n;for(let i=0;i<6;i++)if(a.slots[i]!==2&&b.slots[i]!==2&&a.slots[i]!==b.slots[i])et*=primes[i];if(et!==e)throw Error("decode");normalizedCheck++;if(blocks.every(bl=>bl.some(p=>J%p===0n)))sharedBoth++;if(blocks.every(bl=>bl.some(p=>k%p===0n)))coverage++;if(e*U<=T)low++;conflicts.add(e);let id=a.t+","+b.t+","+k;typed.set(id,(typed.get(id)||0)+1)}
 minPin=Math.min(minPin,pin.size);for(let v of pin.values())maxFiber=Math.max(maxFiber,v)}
 results.push({mode,quota,n:A.length,K:K.size,gcd:G.toString(),T:T.toString(),maxNorm:maxNorm.toString(),sharedBoth,coverage,low,minPin,maxFiber,normalizedCheck,typedLabels:typed.size,maxTyped:Math.max(...typed.values()),conflictClasses:conflicts.size,physicalRadiusOverPeriod:Math.sqrt(Number(maxNorm))/Number(q),A:A.map(a=>({z:a.z.map(String),t:a.t,Z:String(a.Z),slots:a.slots})),B:B.map(a=>({z:a.z.map(String),t:a.t,Z:String(a.Z),slots:a.slots}))})
 }
 return {primes:primes.map(String),q:String(q),factors:factors.map(z=>z.map(String)),results}
}
console.log(JSON.stringify(experiment(),null,2));
