function census(r){
const N=([a,b])=>a*a-a*b+b*b,M=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],gcd=(a,b)=>b?gcd(b,a%b):a,qs=r.qs,P=qs.reduce((a,b)=>a*b,1),b=qs.length;
function hash(vals){let h=14695981039346656037n;for(const v of [...vals].sort((a,b)=>a-b))for(const c of `${v}\n`)h=BigInt.asUintN(64,(h^BigInt(c.charCodeAt(0)))*1099511628211n);return h.toString(16).padStart(16,"0")}
let W=[[0,0,[],0]];
for(let j=0;j<b;j++)W=W.flatMap(([x,y,w,c])=>r.seeds[j].map((s,k)=>{const [a,b]=M(s,r.weights[j]);return [x+2*a-b,y+b,[...w,k],c^(k%2)]}));
let A=W.filter(w=>!w[3]),B=W.filter(w=>w[3]);A.pop();const intervals=new Map(),mult=new Map(),byGcd=new Map();let edges=0;
for(const [x,y,w] of A)for(const [a,c,z] of B){let u=0,v=b-1;while(w[u]===z[u])u++;while(w[v]===z[v])v--;const L=((x-a)**2+3*(y-c)**2)/4,D=P/qs.slice(u,v+1).reduce((a,b)=>a*b,1);if(L%D)throw Error("divisibility");
const key=`${u},${v}`;if(!intervals.has(key))intervals.set(key,new Set());intervals.get(key).add(L);mult.set(L,(mult.get(L)||0)+1);edges++}
for(const L of mult.keys()){const g=gcd(L,P);byGcd.set(g,(byGcd.get(g)||0)+1)}
const labels=[...mult.keys()],coverage=[...intervals.values()].reduce((s,x)=>s+x.size,0),f=hash(labels);if(f!==r.hash)throw Error("palette");
return {qs,n:A.length,K:labels.length,edges,hash:f,intervals:[...intervals].sort().map(([k,S])=>[...k.split(",").map(Number),S.size,hash(S)]),sum_interval_palettes:coverage,overlap_savings:coverage-labels.length,gcd_counts:[...byGcd].sort((a,b)=>a[0]-b[0]),X:Math.max(...labels),d_min:Math.min(...byGcd.keys()),max_label_fiber:Math.max(...mult.values())}
}
const fs=require('fs'); console.log(JSON.stringify(JSON.parse(fs.readFileSync('variable_radix.json','utf8')).map(census)));
