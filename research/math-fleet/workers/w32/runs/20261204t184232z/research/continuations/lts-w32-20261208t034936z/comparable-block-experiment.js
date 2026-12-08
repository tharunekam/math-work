// Exact BigInt research-only experiment
console.log(JSON.stringify((function experiment(){
const assert=(v,m)=>{if(!v)throw Error(m)};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],N=([a,b])=>a*a+b*b;
const prime=p=>{for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>=2};
const block=(start,m)=>{let arr=[];for(let p=start;arr.length<m;p++)if(p%4===1&&prime(p))arr.push(p);return arr};
const factor=p=>{for(let y=2;y*y<p;y+=2){let x=Math.sqrt(p-y*y);if(Number.isInteger(x))return [BigInt(x),BigInt(y)]}throw Error("factor")};
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const blocks=[block(1009,12),block(100003,12)],q=blocks.flat().reduce((a,p)=>a*BigInt(p),1n);
assert(blocks.every(B=>Math.max(...B)<=2*Math.min(...B)),"dyadic");
let words=[{S:[],G:[],z:[1n,0n],tag:[]}];
for(const B of blocks){
 let opts=B.flatMap(p=>[0,1].map(s=>{let [x,y]=factor(p);return {p:BigInt(p),g:[x,s?-y:y]}}));
 words=words.flatMap(w=>opts.map((o,i)=>({S:[...w.S,o.p],G:[...w.G,o.g],z:mul(w.z,o.g),tag:[...w.tag,i]})));
}
words=words.map(w=>{let c=q/w.S.reduce((a,p)=>a*p,1n);return {...w,z:w.z.map(x=>x*c)}});
const W=words.length;
const key=z=>z.join(",");
const scopes=[{u:1n,density:4},{u:3n,density:4},{u:5n,density:3}];
const out=[];
for(const c of scopes){
 const A=words.filter((_,i)=>i%4<c.density).map(w=>({...w,z:w.z.map(x=>x*c.u)}));
 const B=words.filter((_,i)=>(i+1)%4<c.density).map(w=>({...w,z:[-w.z[1],w.z[0]]}));
 const n=A.length;assert(n===B.length&&new Set([...A,...B].map(w=>key(w.z))).size===2*n,"disjoint");
 const P=new Set(),bad=Array(n).fill(0),erasures=Array(n).fill(0),maxGroups=[0,0],nonzeroGroups=[0,0];let g=0n,checks=0;
 for(const b of B){
  const groups=blocks.map(()=>new Map());
  for(const [ai,a] of A.entries()){
   const d=N([a.z[0]-b.z[0],a.z[1]-b.z[1]]);
   assert(d===N(a.z)+N(b.z)-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]),"dot norm");
   P.add(d);g=gcd(g,d);let count=0;
   for(let j=0;j<blocks.length;j++){
    let p=b.S[j];if(a.S[j]===p)continue;
    checks++;
    if(d%(p*p)===0n){const key=a.tag.filter((_,k)=>k!==j).join(",");groups[j].set(key,(groups[j].get(key)||0)+1);count++}
   }
   if(count){bad[ai]++;erasures[ai]+=count}
  }
  groups.forEach((gr,j)=>{for(let v of gr.values()){assert(v<=9,"coset cap");maxGroups[j]=Math.max(maxGroups[j],v);nonzeroGroups[j]++}});
 }
 const E=bad.reduce((a,b)=>a+b,0),C=erasures.reduce((a,b)=>a+b,0);
 assert(C<=n*W*blocks.reduce((s,B)=>s+9/(2*B.length),0),"cover bound");
 const good=n-Math.min(...bad);assert(P.size>=Math.ceil(good/2),"palette");
 assert(blocks.flat().every(p=>g%BigInt(p)!==0n),"primitive");
 out.push({u:String(c.u),n,fullWords:W,pairs:n*n,K:P.size,rawGcd:String(g),checks,badEdges:E,erasures:C,maxConditionalGroup:maxGroups,nonzeroConditionalGroups:nonzeroGroups,largestGoodPin:good,theoremLower:Math.max(0,(n-W*blocks.reduce((s,B)=>s+9/(2*B.length),0))/2)});
}
return {blocks,scopes:out};
})(),null,2));
