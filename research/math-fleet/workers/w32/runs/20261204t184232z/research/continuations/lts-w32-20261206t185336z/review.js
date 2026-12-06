// Independent saved-coordinate and projection-count audit.
function req(ok,msg){if(!ok)throw Error(msg)}
function rem(x,p){let a=x%p;return a<0n?a+p:a}
function gg(a,b){return b===0n?(a<0n?-a:a):gg(b,a%b)}
function iroot(p){let r=2n;while(r*r%p!==p-1n)r++;return r}
function norm(a,b){return a[0]**2n+a[1]**2n+b[0]**2n+b[1]**2n-2n*(a[0]*b[0]+a[1]*b[1])}
function inspect(doc){let a=doc.audit||doc,A=a.A.map(v=>v.map(BigInt)),B=a.B.map(v=>v.map(BigInt)),hist=new Map(),g=0n,n=0,tests=0,hitChecks=0,roots=doc.blocks.map(b=>b.map(q=>[BigInt(q),iroot(BigInt(q))]));
req(A.length===doc.n&&B.length===doc.n,'cardinality');req(new Set([...A,...B].map(v=>v.join(':'))).size===2*doc.n,'disjoint sets');
for(let x of A)for(let y of B){let h=norm(x,y);req(h>0n,'positive');let key=h.toString();hist.set(key,(hist.get(key)||0)+1);g=gg(g,h);n++;
for(let block of roots){let hit=0;for(let [p,r] of block){let u=rem(x[0]+r*x[1],p)===rem(y[0]+r*y[1],p),v=rem(x[0]-r*x[1],p)===rem(y[0]-r*y[1],p);req((u||v)===(h%p===0n),'factor equivalence');hit+=(u||v)?1:0;hitChecks++}req(hit>0,'complete');tests++}}
req(g===1n,'primitive');req(hist.size===a.histogram.length,'histogram size');for(let [h,c] of a.histogram)req(hist.get(h)===c,'histogram multiplicity');
let P=doc.blocks.flat().reduce((a,p)=>a*BigInt(p),1n);req(P.toString()===doc.period,'period');
if(doc.M){let M=BigInt(doc.M),U=BigInt(doc.U);req(M>BigInt(4*doc.s**2)&&M%2n===0n,'stride');for(let i=0;i<roots.length;i++){let ss=new Set();for(let [p] of roots[i]){req((M*M+1n)%p===0n,'stride root');let c=doc.assignedDiagonal[i*(2*doc.s-1)+ss.size];req((U+M*BigInt(c))%p===0n,'assigned line');ss.add(c)}req(ss.size===2*doc.s-1,'unique line assignment')}req(hist.size===2*doc.s**2,'sharp palette')}
return {n,tests,hitChecks,histogram:hist.size}}
function projectionIE(D,ps){let total=0n;for(let mask=0;mask<2**D.length;mask++){let J=D.filter((_,i)=>mask&(1<<i)),v=1n;for(let q of ps){let p=BigInt(q),r=iroot(p),L=new Set(J.map(([x,y])=>rem(BigInt(x)+r*BigInt(y),p))),R=new Set(J.map(([x,y])=>rem(BigInt(x)-r*BigInt(y),p)));v*=BigInt(q-L.size)*BigInt(q-R.size)}total+=J.length%2?-v:v}return total}
function directDP(D,ps){let prev=new Map([[0,1n]]);for(let p of ps){let hits=new Map();for(let x=0;x<p;x++)for(let y=0;y<p;y++){let mask=0;for(let i=0;i<D.length;i++){let [u,v]=D[i];if(((x+u)**2+(y+v)**2)%p===0)mask|=1<<i}hits.set(mask,(hits.get(mask)||0n)+1n)}let next=new Map();for(let [a,c] of prev)for(let [b,e] of hits)next.set(a|b,(next.get(a|b)||0n)+c*e);prev=next}return prev.get(2**D.length-1)||0n}
function audit(docs,counts){let x={witnesses:docs.length,pairs:0,blockChecks:0,primeChecks:0,histogramEntries:0,injectiveCounts:0,noninjectiveCounts:[],diagonalGraphChecks:0};for(let doc of docs){let z=inspect(doc);x.pairs+=z.n;x.blockChecks+=z.tests;x.primeChecks+=z.hitChecks;x.histogramEntries+=z.histogram}
for(let c of counts){let D=Array.from({length:c.d},(_,i)=>[i%3,Math.floor(i/3)]);req(projectionIE(D,c.ps)===BigInt(c.complete),'independent IE');x.injectiveCounts++}
for(let d of [5,7,9])for(let ps of [[5,13],[5,13,17],[5,17,29],[5,13,17,29]]){let D=Array.from({length:d},(_,i)=>[i%3,Math.floor(i/3)]),z=projectionIE(D,ps),w=directDP(D,ps);req(z===w,'noninjective count');x.noninjectiveCounts.push({d,ps,count:String(z)})}
for(let s=2;s<=32;s++){let evens=Array.from({length:2*s-1},(_,i)=>2*(i-s+1)),pairs=evens.map(e=>[e,e<0?-(2*s-1-Math.abs(e)):2*s-1-Math.abs(e)]);req(new Set(pairs.flat()).size===2*pairs.length,'matching distinct');for(let [e,o] of pairs){req(Math.abs(e)+Math.abs(o)===2*s-1&&Math.abs(o)%2===1,'matching edges')}
for(let a=-(2*s-1);a<=2*s-1;a+=2)for(let b=-(2*s-1);b<=2*s-1;b+=2){req(Math.min(Math.abs(a+b),Math.abs(a-b))<=2*s-2,'central cover');x.diagonalGraphChecks++}}
return x}

const fs=require('fs'),path=require('path');const docs=['witnesses','diagonal-witnesses'].flatMap(d=>fs.readdirSync(path.join(__dirname,d)).filter(p=>p.endsWith('.json')).map(p=>JSON.parse(fs.readFileSync(path.join(__dirname,d,p),'utf8'))));console.log(JSON.stringify(audit(docs,JSON.parse(fs.readFileSync(path.join(__dirname,'count-receipt.json'),'utf8'))),null,2));
