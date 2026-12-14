function experiment(){
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a<0n?-a:a}
function add([a,b],[c,d]){let n=a*d+b*c,e=b*d,g=gcd(n,e);return [n/g,e/g]}
function mul([a,b],n){let g=gcd(a*n,b);return [a*n/g,b/g]}
function fac(n){let a=1n;for(let i=2;i<=n;i++)a*=BigInt(i);return a}
function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
function key(x){return x.filter(v=>v>0).sort((a,b)=>b-a).join(",")}
function count(q,x){let d=1n,c={};for(let v of x)c[v]=(c[v]||0)+1;for(let v of Object.values(c))d*=fac(v);return fac(q)/fac(q-x.length)/d}
function integral(rate,es){let pol=new Map([[0n,1n]]);for(let e of es){let p=new Map(pol);for(let [v,c] of pol)p.set(v+e,(p.get(v+e)||0n)-c);pol=p}let z=[0n,1n];for(let [v,c] of pol)if(c)z=add(z,[c*rate,rate+v]);return z}
const r=6,q=8,p=1n,d=2n,a=4n,b=5n,missing=new Set(["5,1","2,2,2"]),ps=parts(r).filter(x=>x.length<=q),rates=new Map;for(let x of ps){let h=x.filter(v=>v===1).length;rates.set(key(x),p**BigInt(x.length)*d**BigInt(r-x.length)*a**BigInt(h)*b**BigInt(r-h))}
let constant=[0n,1n],f=[],g=[];
for(let x of ps){let k=key(x);if(x.length===1||missing.has(k))continue;let rate=rates.get(k),occ=[],abs=[];for(let i=0;i<=x.length;i++){if(i===x.length&&i===q)continue;let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let cs=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(cs.some(z=>missing.has(z)))continue;let e=cs.reduce((z,c)=>z+rates.get(c),0n)-rate;if(e<=0n)throw Error("competitor");if(i===x.length)abs=Array(q-x.length).fill(e);else occ.push(e)}
if(x.length===r)for(let j=0;j<=2;j++)f.push(mul(integral(rate,occ.concat(abs.slice(0,j))),fac(r)));
else if(x.length===r-1)for(let j=0;j<=3;j++)g.push(mul(integral(rate,occ.concat(abs.slice(0,3-j))),BigInt(r-1)*fac(r)/2n));
else constant=add(constant,mul(integral(rate,occ.concat(abs)),count(q,x)*fac(r)/x.reduce((z,v)=>z*fac(v),1n)));
}
let den=[constant,...f,...g].reduce((z,x)=>z/gcd(z,x[1])*x[1],1n);let C=constant[0]*(den/constant[1]),F=f.map(x=>x[0]*(den/x[1])),G=g.map(x=>x[0]*(den/x[1]));let finalDen=den*(BigInt(q)**BigInt(r)-BigInt(q)),edges=[];for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)edges.push([i,j]);const choose2=n=>n*(n-1)/2;const choose3=n=>n*(n-1)*(n-2)/6;
let best=null,total=0n,n=0,signature=new Map,adj=Array(q).fill(0),chosen=[];
function evaluate(){let m=chosen.length,deg=adj.map(x=>{let d=0;while(x){x&=x-1;d++}return d}),z=deg.filter(x=>!x).length,t3=0;for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)for(let k=j+1;k<q;k++)if((adj[i]&(1<<j))&&(adj[i]&(1<<k))&&(adj[j]&(1<<k)))t3++;let w=deg.reduce((s,d)=>s+choose2(d),0),t2=w-3*t3,t1=m*(q-2)-2*t2-3*t3,t0=choose3(q)-t1-t2-t3;let ns=[choose2(q-z)-m,z*(q-z),choose2(z)],ts=[t0,t1,t2,t3];let val=C+ns.reduce((s,v,i)=>s+BigInt(v)*F[i],0n)+ts.reduce((s,v,i)=>s+BigInt(v)*G[i],0n);if(!best||val>best.val)best={val,edges:chosen.map(i=>edges[i]),z,ns,ts,w,t3,ties:1};else if(val===best.val)best.ties++;total+=val;n++;let k=[z,w,t3].join(",");signature.set(k,(signature.get(k)||0)+1)}
function visit(i,m){if(!m){evaluate();return}for(let j=i;j<=edges.length-m;j++){let [u,v]=edges[j];adj[u]^=1<<v;adj[v]^=1<<u;chosen.push(j);visit(j+1,m-1);chosen.pop();adj[u]^=1<<v;adj[v]^=1<<u}}
visit(0,4);let S=10n**50n,avg=total*S/(finalDen*BigInt(n));if(String(avg)!=="55452835673488144604251828042286509247212778261331"||best.ties!==105||best.z!==0)throw Error("prior or optimum mismatch");
function* comps(n,q){if(q===1){yield [n];return}for(let i=0;i<=n;i++)for(let y of comps(n-i,q-1))yield [i,...y]}
const marks=new Set(best.edges.map(e=>e.join(",")));function absent(x){return x.map((v,i)=>v?null:i).filter(v=>v!==null)}function isMissing(x){return missing.has(key(x))||(x.filter(v=>v>0).length===r&&marks.has(absent(x).join(",")))}
let direct=[0n,1n],childCases=0,parentCases=0;for(let x of comps(r,q)){let k=key(x);if(x.filter(v=>v>0).length===1||isMissing(x))continue;childCases++;let rate=rates.get(k),es=[];for(let i=0;i<q;i++){parentCases++;let y=x.slice();y[i]++;let cs=y.flatMap((v,j)=>v?[y.map((w,l)=>w-(j===l?1:0))]:[]);if(cs.some(isMissing))continue;es.push(cs.reduce((z,c)=>z+rates.get(key(c)),0n)-rate)}direct=add(direct,mul(integral(rate,es),fac(r)/x.reduce((z,v)=>z*fac(v),1n)))}
if(direct[0]*den!==best.val*direct[1])throw Error("labelled mismatch");let gg=gcd(best.val,finalDen);return {r,q,m:4,n,signatures:signature.size,avg:String(avg),childCases,parentCases,best:{...best,val:String(best.val),numerator:String(best.val/gg),denominator:String(finalDen/gg),floor:String(best.val*S/finalDen)},coefficientDen:String(den),constant:String(C),F:F.map(String),G:G.map(String)}
}
console.log(JSON.stringify(experiment(),null,2));
