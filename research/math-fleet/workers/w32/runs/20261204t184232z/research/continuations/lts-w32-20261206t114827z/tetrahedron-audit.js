function audit(data){
function exactClass(sizes){
let words=[];for(let i=0;i<sizes[0];i++)for(let j=0;j<sizes[1];j++)for(let k=0;k<sizes[2];k++)words.push([i,j,k]);
let adj=words.map((a,i)=>new Set(words.map((b,j)=>i!==j&&a.some((x,k)=>x===b[k])?j:-1).filter(j=>j>=0)));
let maximal=0,star=0,majority=0,tetra=0,unexpected=0,nonTemplate=0;
function inspect(R){maximal++;let C=R.map(i=>words[i]);let isstar=[0,1,2].some(k=>C.every(w=>w[k]===C[0][k]));
let ismaj=words.some(t=>C.every(w=>w.filter((x,k)=>x===t[k]).length>=2));
let template=words.some(t=>C.every(a=>C.every(b=>a.some((x,k)=>x===b[k]&&x===t[k]))));
if(!template)nonTemplate++;
if(isstar)star++;else if(ismaj)majority++;else{
let domains=[0,1,2].map(k=>[...new Set(C.map(w=>w[k]))].sort((a,b)=>a-b));
let parity=C.map(w=>w.reduce((s,x,k)=>s+domains[k].indexOf(x),0)%2);
let sat=words.filter(w=>C.every(a=>w.some((x,k)=>x===a[k])));
if(C.length===4&&domains.every(d=>d.length===2)&&parity.every(x=>x===parity[0])&&sat.length===4&&!template)tetra++;else unexpected++;
}}
function go(R,P,X){
if(!P.size&&!X.size){inspect(R);return}
let pivot=[...P,...X].sort((a,b)=>[...P].filter(v=>adj[b].has(v)).length-[...P].filter(v=>adj[a].has(v)).length)[0];
for(let v of [...P].filter(v=>!adj[pivot].has(v))){
go([...R,v],new Set([...P].filter(w=>adj[v].has(w))),new Set([...X].filter(w=>adj[v].has(w))));P.delete(v);X.add(v);
}}
go([],new Set(words.map((_,i)=>i)),new Set());let pred=sizes[0]+sizes[1]+sizes[2]+sizes.reduce((a,b)=>a*b,1)+2*sizes.reduce((a,b)=>a*b*(b-1)/2,1);if(unexpected||maximal!==pred||nonTemplate!==tetra)throw Error("classification");return {sizes,maximal,star,majority,tetra,nonTemplate,unexpected,pred};
}
let classification=[[2,2,2],[2,3,4],[3,3,3],[3,4,5],[4,4,4]].map(exactClass);
let rows=[],pairs=0,histEntries=0,certificates=0;const mod=(x,p)=>(x%p+p)%p;
function gcd(a,b){while(b!==0n){let c=a%b;a=b;b=c}return a}
for(let s of data.winners){
let A=s.A,B=s.B,uniq=new Set([...A,...B].map(a=>a.slice(0,2).join(",")));if(A.length!==s.n||B.length!==s.n||uniq.size!==2*s.n)throw Error("cardinality");
if(new Set(A.map(a=>a[2])).size!==16||new Set(B.map(a=>a[2])).size!==16)throw Error("tag occupancy");
let hist=new Map(),g=0n,slotWitness=[new Map(),new Map()],hMax=0n;
for(let i=0;i<A.length;i++)for(let j=0;j<B.length;j++){
let a=A[i],b=B[j],dx=BigInt(a[0])-BigInt(b[0]),dy=BigInt(a[1])-BigInt(b[1]),d=dx*dx+dy*dy;
g=gcd(g,d);if(d>hMax)hMax=d;
hist.set(d.toString(),(hist.get(d.toString())||0)+1);pairs++;
for(let block=0;block<2;block++){
let hits=[],active=0,div=0;
for(let k=3*block;k<3*block+3;k++){let p=BigInt(s.ps[k]),r=BigInt(s.rs[k]);if(d%p===0n)div++;for(let sign of [1n,-1n]){let u=mod(dx+sign*r*dy,p);if(u===0n){let id=k+":"+(sign===1n?"+":"-");hits.push([id,mod(BigInt(a[0])+sign*r*BigInt(a[1]),p).toString()]);if(sign===1n)active++}}}
if(!active||!div)throw Error("uncovered pair");
if(hits.length===1){let [slot,v]=hits[0];if(!slotWitness[block].has(slot))slotWitness[block].set(slot,new Map());slotWitness[block].get(slot).set(v,[i,j])}
}}
if(g!==1n||hist.size!==s.palette.length)throw Error("gcd/size mismatch");
for(let [d,m] of s.palette){if(hist.get(String(d))!==m)throw Error("hist mismatch");histEntries++}
let witnesses=slotWitness.map(m=>{for(let [slot,vals] of m)if(vals.size>=2){certificates++;return {slot,values:[...vals].slice(0,2)}}return null});
rows.push({ps:s.ps,n:s.n,palette:hist.size,maximumNorm:String(hMax),gcd:String(g),witnesses,seed:s.seed,accepted:s.stats.accepted});
}
return {classification,pairs,histEntries,certificates,rows}
}
const fs=require("fs"); console.log(JSON.stringify(audit(JSON.parse(fs.readFileSync(process.argv[2],"utf8"))),null,2));
