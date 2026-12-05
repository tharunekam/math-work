const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function edadd(P,Q,d){if(!P||!Q)return null;let [a,b]=P,[c,e]=Q;let f=mul(d,mul(mul(a,b),mul(c,e))),u=add(one,f),v=sub(one,f);if(!u[0]||!v[0])return null;return [div(add(mul(a,e),mul(b,c)),u),div(sub(mul(b,e),mul(a,c)),v)]}
function normCharts(d,marks,cap){let e=[zero,one,div(one,d)],results=[],stats={charts:0,full:0,anchor:0,possible:0,three:0,max:0};for(let r of [-1,0,1,2]){let E=r===-1?e:e.filter((x,i)=>i!==r).map(x=>div(one,sub(x,e[r]))).concat([zero]);let pts=r===-1?marks:marks.filter(x=>cmp(x,e[r])!==0).map(x=>div(one,sub(x,e[r])));for(let sg of [1,-1]){let roots=(sg===1?[...E]:E.map(neg)).sort(cmp),points=sg===1?pts:pts.map(neg),dlt=sub(roots[2],roots[0]),h=div(sub(roots[1],roots[0]),dlt),w=points.map(v=>div(sub(v,roots[0]),dlt)).filter(x=>cmp(x,one)>0);if(w.length<3)continue;stats.charts++;let big=0,orig=new Map;
for(let i=0;i<w.length;i++){let [p,q]=w[i];let hi=(p-1n)/q;if(hi>Z(cap)){big++;hi=Z(cap)}if(hi<2n||p-hi*q>hi*(hi-1n))continue;
for(let m=hi;m>=2n;m--){let den=p-m*q;if(den>m*(m-1n))break;if((m*(m-1n))%den)continue;let T=R(p,m*q);let m2=div(sub(w[i],h),sub(T,h));if(m2[1]!==1n||m2[0]<2n)continue;orig.set(String(T),T);stats.anchor++}}
if(big<6)stats.full++;stats.possible+=orig.size;for(let T of orig.values()){let gaps=[T,sub(T,h),sub(T,one)],H=gaps.map(x=>x[1]).reduce(lcm),numer=gaps.map(x=>x[0]*(H/x[1])),L=numer.reduce(lcm),abc=numer.map(v=>L/v).sort((a,b)=>a<b?-1:1),inputs=[];for(let u of w){let n=div(sub(u,T),R(L,H));if(n[1]!==1n||n[0]<=0n)continue;let f=abc.reduce((v,a)=>v*(1n+a*n[0]),1n);if(root(f)**2n===f)inputs.push(n[0])}
if(inputs.length>=3){stats.three++;results.push({roots:r,orientation:sg,origin:T.map(String),abc:abc.map(String),marks:inputs.sort((a,b)=>a<b?-1:1).map(String)})}stats.max=Math.max(stats.max,inputs.length)}}}return {stats,results}}
function k12(u,v){let x=u,y=v;while(y){[x,y]=[y,x%y]}return (u/x)*(v/x)}
function rootKernel(n){for(let k=2;k*k<=n;k++)while(n%(k*k)===0)n/=k*k;return n}
const sechMod=[64,63,65,187,23,29,31,37,41,43,47].map(p=>{let s=new Uint8Array(p);for(let x=0;x<p;x++)s[x*x%p]=1;return [p,s]});
function sixValues(z,w,ker){let e1=z.s+w.s,e2=z.p+w.p+z.s*w.s,e3=z.v+w.v+z.s*w.p+w.s*z.p,e4=z.s*w.v+w.s*z.v+z.p*w.p,e5=z.p*w.v+w.p*z.v,A=-4*e1,B=4*e2-e1*e1,ans=[];
for(let sign of [1,-1]){let C=8*sign*ker*z.rt*w.rt,D=16*C+2*A*B+64*e3,E=B*B+2*A*C-64*e4,F=2*B*C+64*e5;if(!Number.isSafeInteger(E)||!Number.isSafeInteger(F)||!Number.isSafeInteger(D))throw Error('exact width');if(!D||!F)continue;let passed=true;
for(let [p,s]of sechMod){let v=(E%p)**2-4*(D%p)*(F%p);if(!s[(v%p+p)%p]){passed=false;break}}if(!passed)continue;let disc=Z(E)**2n-4n*Z(D)*Z(F);if(disc<=0n)continue;let Y=root(disc);if(Y*Y!==disc)continue;let X=[...z.I,...w.I],r1=R(-Z(E)+Y,2n*Z(D)),r2=R(-Z(E)-Y,2n*Z(D));let s=normCharts(div(r1,r2),X.map(x=>div(R(Z(x)),r1)),100000);ans.push({X,sign,r1:r1.map(String),r2:r2.map(String),abc:[D,E,F].map(String),H:[A,B,C].map(String),charts:s})}return ans}
function sieveIntegral(N,lo,hi){let ks=Array.from({length:N+1},(_,i)=>i===0?0:rootKernel(i)),by=new Map,cases=0,splits=[];
for(let c=3;c<=N;c++){for(let j=1;j<c-1;j++)for(let k=j+1;k<c;k++){let ker=k12(k12(ks[j],ks[k]),ks[c]),v=j*k*c,row={I:[j,k,c],s:j+k+c,p:j*k+j*c+k*c,v,rt:Math.sqrt(v/ker)};if(!Number.isInteger(row.rt))throw Error('kernel');if(j>=lo&&j<=hi){let others=by.get(ker)||[];for(let z of others){if(z.I[2]>=j)continue;let g=1;for(let a of [...z.I,...row.I]){if(g===1&&a!==z.I[0])break;if(a===z.I[0])g=a;else {let b=a;while(b){[g,b]=[b,g%b]}}}if(g!==1)continue;cases++;splits.push(...sixValues(z,row,ker))}}
let group=by.get(ker);if(group)group.push(row);else by.set(ker,[row])}}
return{cases,splits}}
function signedPool(row,rad){const [D,E,F]=row.abc.map(Z),[A,B,C]=row.H.map(Z),r1=row.r1.map(Z),r2=row.r2.map(Z),roots=[zero,r1,r2],curve=x=>add(add(mul(R(D),mul(x,sq(x))),mul(R(E),sq(x))),mul(R(F),x));
function plus(P,Q){if(!P)return Q;if(!Q)return P;let [x,y]=P,[u,v]=Q,m;if(!cmp(x,u)){if(cmp(y,v)||!y[0])return null;m=div(add(add(mul(R(3n*D),sq(x)),mul(R(2n*E),x)),R(F)),mul(R(2n),y))}else m=div(sub(y,v),sub(x,u));let z=sub(sub(div(sub(sq(m),R(E)),R(D)),x),u);return [z,sub(mul(m,sub(x,z)),y)]}
let gen=(row.X||row.I).map(k=>{let x=row.X?Z(k):Z(k)**2n,y=8n*x**3n+A*x*x+B*x+C;if(cmp(sq(R(y)),curve(R(x))))throw Error('Mestre identity');return [R(x),R(y)]});
let pts=new Map;function visit(P,rem,first){if(P){if(cmp(sq(P[1]),curve(P[0])))throw Error('chord');pts.set(String(P[0]),P[0])}if(!rem)return;for(let i=first;i<gen.length;i++)for(let j of (P?[1,-1]:[1])){let Q=j===1?gen[i]:[gen[i][0],neg(gen[i][1])];let S=plus(P,Q);if(S)visit(S,rem-1,i)}}
visit(null,rad,0);let full=new Map(pts);for(let x of pts.values())for(let i=0;i<3;i++){let g=sub(x,roots[i]);if(!g[0])continue;let z=add(roots[i],div(mul(sub(roots[i],roots[(i+1)%3]),sub(roots[i],roots[(i+2)%3])),g));full.set(String(z),z)}
let marks=[...full.values()].map(x=>div(x,r1)),z=normCharts(div(r1,r2),marks,65536);return {count:marks.length,...z}}

const ledger=sieveIntegral(110,1,110);
const receipt={tuples:ledger.cases,split:ledger.splits.length,selected:0,points:0,full:0,charts:0,models:{}};
for(const row of ledger.splits){if(row.charts.stats.max<2)continue;const r=signedPool(row,4);receipt.selected++;receipt.points+=r.count;receipt.full+=r.stats.full;receipt.charts+=r.stats.charts;for(const hit of r.results){const key=hit.abc.join(',');receipt.models[key]=[...new Set([...(receipt.models[key]||[]),...hit.marks])].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1)}}
console.log(JSON.stringify(receipt,null,2));
