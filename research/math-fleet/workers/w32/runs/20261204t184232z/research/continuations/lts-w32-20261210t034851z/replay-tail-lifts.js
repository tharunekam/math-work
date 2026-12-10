const fs=require('fs');
function replayNew(sources){
const N=(x,y)=>x*x+y*y, mod=(x,p)=>(x%p+p)%p, gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a}, assert=(x,m)=>{if(!x)throw Error(m)};
const gauss=p=>{for(let a=1n;a*a<p;a++){for(let b=1n;a*a+b*b<=p;b++)if(a*a+b*b===p)return [a,b]}throw Error("split")};
const inv=(a,p)=>{let t=1n,b=p-2n;while(b){if(b&1n)t=t*a%p;a=a*a%p;b>>=1n}return t};
let checks={configurations:0,orderedPairs:0,pointPrimeChecks:0,edgePrimeChecks:0,primeCertifications:0,normOnlyLabels:0,primitive:0,strictCutoff:0},records=[];
function check(blocks,A,expected,category,sign=1){
 const ps=blocks.flat().map(BigInt),sizes=blocks.map(b=>b.length),q=ps.reduce((a,p)=>a*p,1n);
 const roots=ps.map((p,i)=>{for(let j=2n;j*j<=p;j++)assert(p%j!==0n,"prime");checks.primeCertifications++;let [a,b]=gauss(p);if(i===ps.length-2&&sign===-1)b=-b;let t=mod(-a*inv(mod(b,p),p),p);assert(mod(t*t+1n,p)===0n,"root");return t});
 const points=A.map(z=>z.map(BigInt)),n=points.length,keys=new Set(points.map(z=>z.join(",")));
 assert(n===sizes.reduce((a,b)=>a*b,1)&&keys.size===n&&points.every(([x,y])=>!keys.has([-x,-y].join(","))),"balanced/disjoint");
 let omissions=[],offset=0;for(let i=0;i<n;i++){let rem=i,slots=[];for(let j=sizes.length-1;j>=0;j--){slots.unshift(rem%sizes[j]);rem=Math.floor(rem/sizes[j])}let ss=new Set(),off=0;for(let j=0;j<sizes.length;j++){ss.add(off+slots[j]);off+=sizes[j]}omissions.push(ss);for(let j=0;j<ps.length;j++){assert((mod(points[i][0]+roots[j]*points[i][1],ps[j])===0n)===!ss.has(j),"point prime signature");checks.pointPrimeChecks++}}
 let labels=new Map(),vectors=new Set(),g=0n,X=0n;
 for(let [x,y] of points)if(N(x,y)>X)X=N(x,y);
 for(let i=0;i<n;i++)for(let j=0;j<n;j++){let x=points[i][0]+points[j][0],y=points[i][1]+points[j][1],L=N(x,y);assert(L>0n,"positive");g=gcd(g,L);let key=x+","+y;if(!labels.has(L))labels.set(L,new Set());labels.get(L).add(key);vectors.add(key);for(let t=0;t<ps.length;t++){let om=omissions[i].has(t)||omissions[j].has(t);assert((mod(x+roots[t]*y,ps[t])!==0n)===om,"exact vector omission");if(!om)assert(L%ps[t]===0n,"norm coverage");checks.edgePrimeChecks++}checks.orderedPairs++}
 assert(labels.size===expected.K,"K");let v=sizes.reduce((a,k)=>a*k*(k+1)/2,1);assert(vectors.size===v,"vector formula");
 if(expected.V!==undefined)assert(vectors.size===expected.V,"saved V");
 if(expected.primitive!==undefined)assert(String(g)===expected.primitive,"gcd");if(expected.gcd!==undefined)assert(String(g)===expected.gcd,"gcd");
 if(expected.maxNorm!==undefined)assert(String(X)===expected.maxNorm,"radius");if(expected.cap!==undefined)assert(String(X)===expected.cap,"radius");
 if(expected.strictSubperiod!==undefined)assert((4n*X<q)===expected.strictSubperiod,"cutoff");
 let normOnly=[...labels].filter(([l,s])=>s.size>1).map(([l,s])=>({L:String(l),vectors:[...s].sort()}));
 if(expected.normOnly!==undefined)assert(JSON.stringify(normOnly.sort((a,b)=>a.L.localeCompare(b.L)))===JSON.stringify(expected.normOnly.map(x=>({L:x.L,vectors:x.vectors.slice().sort()})).sort((a,b)=>a.L.localeCompare(b.L))),"norm-only witness");
 checks.configurations++;checks.normOnlyLabels+=normOnly.length;if(g===1n)checks.primitive++;if(4n*X<q)checks.strictCutoff++;
 records.push({category,n,K:labels.size,V:v,primitive:String(g),X:String(X),strictSubperiod:4n*X<q,normOnly});
}
for(let x of sources.tail.results)check(x.blocks,x.A,x,"diagonal-tail");
for(let x of sources.search){let blocks=[];for(let i=0;i<x.ps.length;i+=2)blocks.push(x.ps.slice(i,i+2));for(let k of ["base","initial","best"])if(x[k])check(blocks,x[k].coords,x[k],"gaussian-"+k)}
for(let x of sources.strong.strong.result)check(x.blocks,x.A,x,"strong-tail");
for(let x of sources.strong.lift.outputs)check([[5,13],[17,29],[37,41],[x.p,x.r]],x.A,x,"lift",x.sign);
return {checks,records}
}
const rd=x=>JSON.parse(fs.readFileSync(x,'utf8'));
console.log(JSON.stringify(replayNew({tail:rd(process.argv[2]),search:rd(process.argv[3]),strong:rd(process.argv[4])}),null,2));
