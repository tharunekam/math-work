function sweep(){
const H=[[0n,0n],[1n,0n],[-1n,0n],[0n,1n],[0n,-1n],[1n,1n],[-1n,-1n]];
const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],con=([a,b])=>[a-b,-b],N=([a,b])=>a*a-a*b+b*b,key=z=>z.join(","),par=z=>Number(z[0]&1n)+2*Number(z[1]&1n),dot=(a,b)=>((a&b)===3?0:Number((a&b)!==0));
const D=[...new Map(H.flatMap(a=>H.map(b=>sub(a,b))).map(z=>[key(z),z])).values()];
function root(p){for(let a=1;a<=2*Math.sqrt(p)+1;a++)for(let b=1;b<=2*Math.sqrt(p)+1;b++)if(a*a-a*b+b*b===p)return [BigInt(a),BigInt(b)];throw Error("not split "+p)}
function weights(ps,signs){let gs=ps.map((p,i)=>signs>>i&1?con(root(p)):root(p));return gs.map((g,j)=>gs.reduce((a,h,k)=>mul(a,k===j?con(h):h),[1n,0n]));}
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
function run(ps,signs,outer,outerSigns){let w=weights(ps,signs);if(outer)w=weights(outer,outerSigns).flatMap(z=>w.map(t=>mul(z,t)));
const b=w.length,n=(7**b-1)/2,common=N(w[0]),primes=[...new Set([...ps,...(outer||[])])];if(!w.every(z=>N(z)===common))throw Error("height");
let chars=[[1]];for(let j=1;j<b;j++)chars=chars.flatMap(c=>[1,2,3].map(k=>[...c,k]));
let bits=Array.from({length:4**b},(_,v)=>chars.reduce((m,c,i)=>{let p=0;for(let j=0;j<b;j++)p^=dot(c[j],v>>(2*j)&3);return p?m|(1n<<BigInt(i)):m},0n));
const W=w.map(z=>D.map(d=>[mul(z,d),par(d)])),labels=new Map();
function visit(j,z,v){if(j===b){if(!bits[v])return;let L=N(z);labels.set(L,(labels.get(L)||0n)|bits[v]);return}
for(let [d,r] of W[j])visit(j+1,add(z,d),v|(r<<(2*j)))}
visit(0,[0n,0n],0);
let pts=[{z:[0n,0n],v:0}];for(let j=0;j<b;j++)pts=pts.flatMap(t=>H.map(d=>({z:add(t.z,mul(w[j],d)),v:t.v|(par(d)<<(2*j))})));
if(new Set(pts.map(t=>key(t.z))).size!==pts.length)return {ps,signs,outer,outerSigns,injective:false};
let counts=chars.map(()=>0);for(let m of labels.values())for(let i=0;i<chars.length;i++)if(m>>BigInt(i)&1n)counts[i]++;
const best=Math.min(...counts),idx=counts.indexOf(best),c=chars[idx],target=1n<<BigInt(idx);
let S=new Set([...labels].filter(([L,m])=>m&target).map(([L])=>L)),G=0n;for(let L of S)G=gcd(G,L);
let A=pts.filter(t=>(bits[t.v]&target)===0n).map(t=>t.z),B=pts.filter(t=>(bits[t.v]&target)!==0n).map(t=>t.z);
(A.length>B.length?A:B).pop();if(A.length!==n||B.length!==n)throw Error("balance");
let radius=0n;for(let z of [...A,...B])if(N(z)>radius)radius=N(z);
let active=primes.filter(p=>[...S].some(L=>L%BigInt(p)===0n)&&[...S].some(L=>L%BigInt(p)!==0n)).length;
let phys=c.map((_,j)=>par(w[j])); // normalized covector for physical x parity
let pc=w.map(z=>{let a=dot(1,par(z)),d=dot(1,par(mul(z,[0n,1n])));return a+2*d});
let f=pc[0]; // convert to equivalent global multiplication by unit to first covector 1
for(let u of H.slice(1)){let t=w.map(z=>{let q=mul(z,u);return dot(1,par(q))+2*dot(1,par(mul(q,[0n,1n]))) });if(t[0]===1){pc=t;break}}
const physIndex=chars.findIndex(t=>t.join()===pc.join());
let physical=counts[physIndex]; if(physIndex<0)throw Error("physical parity");
let hash=14695981039346656037n;for(let L of [...S].sort((a,b)=>a<b?-1:a>b?1:0))for(let ch of L.toString()+"\n")hash=BigInt.asUintN(64,(hash^BigInt(ch.charCodeAt(0)))*1099511628211n);
return {ps,signs,outer,outerSigns,injective:true,b,n,weights:w.map(key),common:common.toString(),radius2:radius.toString(),subperiod:radius<common*common,counts,best,base:counts[0],physical,bestChar:c,active,primeCount:primes.length,gcd:G.toString(),labelFNV64:hash.toString(16).padStart(16,"0"),wordEvaluations:19**b};
}
const cases=[],pool=[7,13,19,31,37,43,61,73];
for(let i=0;i<pool.length;i++)for(let j=i+1;j<pool.length;j++)for(let s of [0,2])cases.push(run([pool[i],pool[j]],s,null,0));
for(let ps of [[7,13,19],[7,13,31],[7,19,31],[13,19,31],[13,37,61],[7,37,73],[13,1009,10069]])for(let s of [0,2,4,6])cases.push(run(ps,s,null,0));
for(let ps of [[7,13,19,31],[13,37,61,73],[7,19,43,73]])for(let s of [0,2,4,6,8,10,12,14])cases.push(run(ps,s,null,0));
for(let ps of [[7,13],[13,37]])for(let os of [[19,31],[43,61],[1009,1021],[10009,10069]])for(let s of [0,2])cases.push(run(ps,0,os,s));
return {cases};
}
console.log(JSON.stringify(sweep(),null,2));
