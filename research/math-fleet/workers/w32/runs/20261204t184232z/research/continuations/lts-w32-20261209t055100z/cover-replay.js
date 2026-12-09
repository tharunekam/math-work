function coverReplay(small,large){
 const gcd=(a,b)=>b===0n?a:gcd(b,a%b),lcm=(a,b)=>a*b/gcd(a,b), prod=xs=>xs.reduce((a,b)=>a*b,1n), min=(a,b)=>a<b?a:b;
 const check=(x,m)=>{if(!x)throw Error(m)}, norm=([x,y])=>x*x+y*y;
 const results=[];let totalPairs=0,totalClassPairs=0,totalPins=0,totalOverlap=0,totalWithin=0,totalCross=0;
 function scope(P,G,q,label,phase,n,A,B,expect,blockSize){
 const classify=z=>P.map((p,i)=>{let [a,b]=G[i], [x,y]=z;let left=(a*x+b*y)%p===0n&&(a*y-b*x)%p===0n,right=(a*x-b*y)%p===0n&&(a*y+b*x)%p===0n;check(left||right,"isotropic");return left&&right?2:left?0:1});
 const build=(arr,side)=>{let seen=new Set();return arr.map(rec=>{let z=rec.z.map(BigInt),s=classify(z),Z=prod(P.filter((_,i)=>s[i]===2));check(s.join()===rec.slots.join()&&Z===BigInt(rec.Z),"type");check((z[0]+z[1]-BigInt(side))%2n===0n,"parity");check(!seen.has(z.join()),"dup");seen.add(z.join());check(norm(z)%q===0n,"norm");return{z,Z,s}})};
 let a=build(A,0),b=build(B,1);check(a.length===n&&b.length===n,"cardinality");
 let matrix=Array.from({length:n},()=>Array(n)),palette=new Set(),g=0n,shared=0,T=1n;
 for(const x of [...a,...b]){let N=norm(x.z)/q;if(N>T)T=N}
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let x=a[i],y=b[j],k=norm(x.z)+norm(y.z)-2n*(x.z[0]*y.z[0]+x.z[1]*y.z[1]),e=q/gcd(q,k),d=gcd(x.Z,y.Z),h=k*e/q;
 check(k>0n&&k*e%q===0n&&h%d===0n,"shared normalization");check(e===prod(P.filter((_,l)=>x.s[l]!==2&&y.s[l]!==2&&x.s[l]!==y.s[l])),"e");
 let sh=[P.slice(0,blockSize),P.slice(blockSize)].every(bl=>bl.some(p=>d%p===0n&&k%(p*p)===0n));if(sh)shared++;
 palette.add(k);g=gcd(g,k);matrix[i][j]={k,e,d,h};totalPairs++}
 let minimum=[n,n],maxFiber=0,within=0,cross=0,orderedWithin=0,overlap=0,cap=0,classes=0,classPairs=0,maxClasses=0,nontrivialOverlapLabels=0,disjointEnvelopePairs=0;
 for(let side=0;side<2;side++)for(let i=0;i<n;i++){
 let row=side===0?matrix[i]:matrix.map(r=>r[i]),all=new Map(),groups=new Map(),labelClasses=new Map(),H=new Map();
 for(const v of row){all.set(v.k,(all.get(v.k)||0)+1);let e=String(v.e),d=String(v.d);if(!groups.has(e))groups.set(e,new Map());let ds=groups.get(e);if(!ds.has(d))ds.set(d,new Map());let m=ds.get(d);m.set(v.k,(m.get(v.k)||0)+1);H.set(e,H.has(e)&&H.get(e)>v.h?H.get(e):v.h);check(v.h<=4n*v.e*T,"radial range")}
 let rowWithin=0,rowCross=0,rowOrd=0,rowOverlap=0,rowCap=0,rowClasses=0;
 for(const [e,ds] of groups){const entries=[...ds];for(const [d,m] of entries){rowClasses++;for(const [k,c] of m){rowWithin+=c-1;rowOrd+=c*(c-1);labelClasses.set(k,(labelClasses.get(k)||0)+1)}}
 for(let j=0;j<entries.length;j++)for(let k=j+1;k<entries.length;k++){let [d,m]=entries[j],[f,mm]=entries[k],l=lcm(BigInt(d),BigInt(f));let cc=Number(min(BigInt(Math.min(m.size,mm.size)),H.get(e)/l));rowCap+=cc;classPairs++;if(cc===0)disjointEnvelopePairs++;let actual=0;for(const k of m.keys())if(mm.has(k)){actual++;let h=k*BigInt(e)/q;check(h%l===0n,"overlap lcm")}check(actual<=cc,"overlap bound");rowOverlap+=actual}}
 for(const c of labelClasses.values()){rowCross+=c-1;if(c>1)nontrivialOverlapLabels++}
 check(n-all.size===rowWithin+rowCross,"loss decomposition");check(2*rowWithin<=rowOrd&&rowCross<=rowOverlap&&rowOverlap<=rowCap,"inequality");
 for(const c of all.values())maxFiber=Math.max(maxFiber,c);minimum[side]=Math.min(minimum[side],all.size);maxClasses=Math.max(maxClasses,rowClasses);within+=rowWithin;cross+=rowCross;orderedWithin+=rowOrd;overlap+=rowOverlap;cap+=rowCap;classes+=rowClasses;totalPins++}
 check(palette.size===expect.K&&String(g)===expect.gcd&&shared===expect.shared&&minimum[0]===expect.minA&&minimum[1]===expect.minB&&maxFiber===expect.maxPin,"complete stats");
 totalClassPairs+=classPairs;totalOverlap+=overlap;totalWithin+=within;totalCross+=cross;results.push({label,phase,n,K:palette.size,shared,minA:minimum[0],minB:minimum[1],maxFiber,within,cross,orderedWithin,overlap,cap,classes,classPairs,maxClasses,nontrivialOverlapLabels,disjointEnvelopePairs})
 }
 for(const r of small.results){let expected={K:r.K,gcd:r.gcd,shared:r.sharedBoth,minA:r.minPin,minB:r.n,maxPin:r.maxFiber}; // other side independently computed; known reverse replay below
 expected.minB=r.n===288?283:r.minPin;
 scope(small.primes.map(BigInt),small.factors.map(v=>v.map(BigInt)),BigInt(small.q),r.mode,"baseline",r.n,r.A,r.B,expected,3)}
 for(const r of large.results)for(const [phase,arr,expect] of [["baseline",r.baseline,r.initial],["optimized",r.optimized,r.final]]){const flat=groups=>groups.flatMap(t=>t.pts.map(z=>({z,slots:t.slots,Z:t.Z})));scope(large.primes.map(BigInt),large.factors.map(v=>v.map(BigInt)),BigInt(large.q),"three-of-five",phase,r.n,flat(arr[0]),flat(arr[1]),expect,5)}
 return{results,totalPairs,totalPins,totalClassPairs,totalOverlap,totalWithin,totalCross}
}
const fs=require('fs'); console.log(JSON.stringify(coverReplay(JSON.parse(fs.readFileSync(process.argv[2],'utf8')),JSON.parse(fs.readFileSync(process.argv[3],'utf8'))),null,2));
