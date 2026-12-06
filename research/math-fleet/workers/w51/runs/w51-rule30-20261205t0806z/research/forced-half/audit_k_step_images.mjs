function multiImageAudit(){
const advance=(s,y)=>(s&1)*2+(y^((s>>1)|(s&1)));
const layer=(k,s,y)=>{let out=0;for(let j=0;j<k;j++){const a=(s>>(2*j))&3;out|=advance(a,y)<<(2*j);y=a&1;}return out;};
const subsets=(k)=>{const n=4**k,table=[0,1].map(y=>Array.from({length:n},(_,s)=>layer(k,s,y))),masks=[1n],map=new Map([[1n,0]]),graph=[];
for(let i=0;i<masks.length;i++){const t=masks[i];graph[i]=table.map(row=>{let f=0n;for(let s=0;s<n;s++)if((t>>BigInt(row[s]))&1n)f|=1n<<BigInt(s);if(!map.has(f)){map.set(f,masks.length);masks.push(f);}return map.get(f);});}return {n,masks,graph};};
const results=[];let scalar=0;
for(const k of [1,2,3]){const {n,masks,graph}=subsets(k),D=2**k,initial=Array.from({length:D},(_,w)=>{let out=0n;for(let hist=0;hist<D;hist++){let s=0;for(let j=0;j<k;j++){const t=k-1-j;s|=(2*((w>>t)&1)+((hist>>t)&1))<<(2*j);}out|=1n<<BigInt(s);}return out;});
let weights=masks.map((_,i)=>BigInt(i===0));const counts=[];
for(let N=0;N<=100;N++){
if(N>=k){const count=initial.map(mask=>masks.reduce((a,s,i)=>a+((s&mask)?weights[i]:0n),0n));if(N<=18){for(let w=0;w<D;w++){let ys=new Set();for(let x=0;x<2**(N-k);x++){let y=x;for(let t=0;t<k;t++)y=(y>>1)^(y|(2*y+((w>>t)&1)));ys.add(y);scalar++;}if(BigInt(ys.size)!==count[w])throw Error("packed / automaton disagreement");}}
if([10,20,40,60,100].includes(N))counts.push({width:N,images:count.map(String)});}
const more=weights.map(()=>0n);for(let j=0;j<graph.length;j++){more[graph[j][0]]+=weights[j];more[graph[j][1]]+=weights[j];}weights=more;}
results.push({k,state_pairs:n,reachable_subsets:masks.length,dyadic_density:"1/"+(4**k),counts});}
return {exact_direct_steps:scalar,largest_direct_output_width:18,results};}

console.log(JSON.stringify(multiImageAudit(),null,2));
