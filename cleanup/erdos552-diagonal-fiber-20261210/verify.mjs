// Exact independent regression; run node verify.mjs.
function verify(){
const out={fieldOrders:0,fieldDivisionChecks:0,liftGraphs:0,liftVertices:0,liftEdges:0,codegreePairs:0,withinFiberPairs:0,primeSquareBandCases:0,diagonalMatrices:0,regularDiagonalMatrices:0,rigidDiagonalMatrices:0,ridgeLineIdentities:0,divisibilityBounds:0};
function check(x,msg){if(!x)throw Error(msg)}
function field(p,f){let m=f.length-1,q=p**m;const mod=x=>((x%p)+p)%p;function digits(x){return Array.from({length:m},()=>{let a=x%p;x=Math.floor(x/p);return a})}function pack(a){return a.reduceRight((x,y)=>x*p+mod(y),0)}const add=(x,y)=>{let a=digits(x),b=digits(y);return pack(a.map((z,i)=>z+b[i]))};const sub=(x,y)=>{let a=digits(x),b=digits(y);return pack(a.map((z,i)=>z-b[i]))};const mul=(x,y)=>{let a=digits(x),b=digits(y),c=Array(2*m-1).fill(0);for(let i=0;i<m;i++)for(let j=0;j<m;j++)c[i+j]+=a[i]*b[j];for(let i=2*m-2;i>=m;i--){let t=mod(c[i]);for(let j=0;j<m;j++)c[i-m+j]-=t*f[j]}return pack(c.slice(0,m))};for(let a=1;a<q;a++){let s=new Set();for(let b=0;b<q;b++){s.add(mul(a,b));out.fieldDivisionChecks++}check(s.size===q,"not field")}out.fieldOrders++;return {q,add,sub,mul}}
const fields=[3,5,7,11,13,17,19,23,31].map(p=>field(p,[0,1])).concat([field(2,[1,1,1]),field(2,[1,1,0,1]),field(3,[1,0,1]),field(2,[1,1,0,0,1]),field(5,[2,0,1])]);
for(const {q,add,sub,mul} of fields){
let sizes=q<=13?Array.from({length:q},(_,i)=>i+1):[1,2,3,q-3,q-2,q-1,q];
for(let r of sizes){let degrees=q<=13?Array.from({length:Math.floor((r-1)/2)+1},(_,i)=>2*i):[...new Set([0,Math.min(2,2*Math.floor((r-1)/2)),2*Math.floor((r-1)/2)])];for(let k of degrees){
let n=r*q,adj=Array.from({length:n},()=>[]);
for(let a=0;a<r;a++)for(let b=0;b<q;b++)for(let j=1;j<=k/2;j++)for(let sign of [-1,1]){let c=(a+sign*j+r)%r,d=sub(mul(a,c),b);adj[a*q+b].push(c*q+d)}
let codeg=new Uint8Array(n*n);
for(let z=0;z<n;z++){let ns=adj[z];check(ns.length===k&&new Set(ns).size===k&&!ns.includes(z),"degree");for(let y of ns){check(adj[y].includes(z),"symmetry");check(add(z%q,y%q)===mul(Math.floor(z/q),Math.floor(y/q)),"field equation")}for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){let x=Math.min(ns[i],ns[j]),y=Math.max(ns[i],ns[j]);check(++codeg[x*n+y]===1,"C4");out.codegreePairs++}}
for(let a=0;a<r;a++)for(let b=0;b<q;b++)for(let d=b+1;d<q;d++){check(codeg[(a*q+b)*n+a*q+d]===0,"same fiber");out.withinFiberPairs++}
out.liftGraphs++;out.liftVertices+=n;out.liftEdges+=n*k/2;
}}}
for(let p of [3,5,7,11,13,17,19,23,31])for(let c=0;c<p-2;c++){let h=(c+1)%2===1?c+1:c+2,k=p-h;if(k>=2){check(k%2===0&&(k+c+1)**2<=p*p&&p*p<(k+c+3)**2,"band");out.primeSquareBandCases++}}
for(let p of [3,5,7]){let edges=[];for(let i=0;i<p;i++)for(let j=i+1;j<p;j++)edges.push([i,j]);for(let mask=0;mask<2**edges.length;mask++){out.diagonalMatrices++;let d=Array(p).fill(0),M=Array.from({length:p},()=>Array(p).fill(0));for(let l=0;l<edges.length;l++)if((mask>>>l)&1){let [i,j]=edges[l];d[i]++;d[j]++;M[i][j]=M[j][i]=1}let t=d[0];if(!d.every(x=>x===t))continue;out.regularDiagonalMatrices++;check(t%2===0,"odd degree on odd order");if(t===0)continue;let L=Array.from({length:p-1},(_,j)=>Array(p).fill(0));for(let i=0;i<p;i++)for(let j=0;j<p;j++)if(M[i][j])for(let u=1;u<p;u++)L[u-1][(i-u*j+p*p)%p]++;let H=L.map((ls,u)=>ls.some(x=>x!==t)?u+1:0).filter(Boolean),s=H.length;check(s>=1,"nonconstant binary with no ridge");for(let i=0;i<p;i++)for(let j=0;j<p;j++){let sum=H.reduce((v,u)=>v+L[u-1][(i-u*j+p*p)%p],0);check(sum===p*M[i][j]+(s-1)*t,"line identity");out.ridgeLineIdentities++}if(p>(s-1)**2*t){check(s===1&&H[0]===1,"hollow symmetric ridge not slope one");out.rigidDiagonalMatrices++}}}
for(let p=3;p<=1001;p+=2){for(let e=0;e<=p-1;e+=2){let t=0;while((t+2)*(t+1)<=e)t+=2;check(t*(t-1)<=e&&(t+2)*(t+1)>e,"even bound");for(let s=2;s<=p-1;s+=2)if((p-1)%s===0&&e%s===0&&e>0&&p<=(s-1)**2*t){check(p*p<=2*e**5,"shortfall bound");out.divisibilityBounds++}}}
return out;
}
console.log(JSON.stringify(verify(),null,2));
