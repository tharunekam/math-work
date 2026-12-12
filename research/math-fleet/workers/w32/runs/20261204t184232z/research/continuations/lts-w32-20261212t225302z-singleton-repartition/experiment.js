function run(){
const P=[5,13,17,29,37,41,53,61,73,89,97,101,109,113,137], add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],bar=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,mod=(a,m)=>(a%m+m)%m;
function inv(a,m){let x=1n,y=0n,b=m;a=mod(a,m);while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,m)}
function crt(rs,ms){let x=0n,M=1n;for(let i=0;i<ms.length;i++){x+=M*mod((rs[i]-x)*inv(M,ms[i]),ms[i]);M*=ms[i]}return mod(x,M)}
function gp(p,k){for(let a=1;a*a<p;a++){let b=Math.sqrt(p-a*a);if(Number.isInteger(b)&&a<b){let g=[1n,0n];while(k--)g=mul(g,[BigInt(b),BigInt(a)]);return g}}throw Error("rep")}
function* combos(xs,k,i=0,pre=[]){if(!k){yield pre;return}for(;i<=xs.length-k;i++)yield* combos(xs,k-1,i+1,[...pre,xs[i]])}
function coeff(ps,mask){let ms=ps.map(p=>BigInt(p)**2n),M=ms.reduce((a,b)=>a*b,1n),c=[],d=[];ps.forEach((p,i)=>{let [x,y]=gp(p,2);if(mask>>i&1)[x,y]=[y,x];c.push(x*M/ms[i]);d.push(y*M/ms[i])});return {M,c,d}}
function sums(v){let s=[0n];for(let x of v)s=s.flatMap(y=>[y+x,y-x]);return s}
function axis(v){return sums(v.slice(1)).map(x=>x+v[0])}
let search=[],hits=[];
for(let t of [3,4,5]){let count=0,orbitCount=0,hit=0;for(let ps of combos(P.slice(0,t===5?10:15),t))for(let mask=0;mask<1<<(t-1);mask++){let {M,c,d}=coeff(ps,mask),x=axis(c),y=axis(d),s=new Set;for(let u of x)for(let v of y){let L=u*u+v*v;if(L%M)throw Error("nondiv");s.add((L/M).toString())}let expected=x.length*y.length;count++;orbitCount+=expected;if(s.size<expected){hit++;if(hits.length<30)hits.push({ps,mask,K:s.size,expected})}}search.push({t,count,orbitCount,hit})}
function points(c,d,t,col){let xs=[],ys=[];for(let j=0;j<t.length;j++){let a=t[j];if(a===col||a==="X"&&col==="A"||a==="Y"&&col==="B")xs.push(c[j]);if(a===col||a==="Y"&&col==="A"||a==="X"&&col==="B")ys.push(d[j])}return sums(xs).flatMap(u=>sums(ys).map(v=>[u,v]))}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
function palette(A,B,M){let n=A.length,pal=new Set,gg=0n,minA=n,minB=n,maxFiber=1,coll=0;let all=new Set([...A,...B].map(String));if(n!==B.length||all.size!==2*n)throw Error("distinct");let maxR=[...A,...B].map(N).reduce((a,b)=>a>b?a:b,0n);
for(let color=0;color<2;color++)for(let a of color?B:A){let f=new Map;for(let b of color?A:B){let L=N(sub(a,b));if(L%M)throw Error("cross div");let lab=(L/M).toString();if(!color){pal.add(lab);gg=gcd(gg,L)}f.set(lab,1+(f.get(lab)||0))}if(color)minB=Math.min(minB,f.size);else minA=Math.min(minA,f.size);for(let v of f.values()){maxFiber=Math.max(maxFiber,v);coll+=v*(v-1)/2}}
return {pal,n,K:pal.size,minA,minB,maxFiber,coll,sub:maxR<M*M,gcdOverM:(gg/M).toString(),maxR2:maxR.toString()}}
let rows=[],edges=0;
for(let ps of [[5,13,17,29],[5,13,101,109],[17,29,37,101,109,113],[5,13,17,29,101,109,113,137],[101,109,113,137,1009,1013,1021,1033]]){let t=ps.length,mask=Array.from({length:t},(_,i)=>i%2?1<<i:0).reduce((a,b)=>a+b,0),{M,c,d}=coeff(ps,mask);
let full=null;for(let k=0;k<=t/2;k++){let assignment=[...Array(k).fill("A"),...Array(k).fill("B"),...Array.from({length:t-2*k},(_,i)=>i%2?"Y":"X")];let A=points(c,d,assignment,"A"),B=points(c,d,assignment,"B"),{pal,...r}=palette(A,B,M);if(r.n!==1<<t)throw Error("balance");if(full===null)full=pal;else if(pal.size!==full.size||[...pal].some(x=>!full.has(x)))throw Error("repartition");edges+=r.n*r.n;rows.push({ps,assignment:assignment.join(""),...r,M:M.toString()})}}
function sharp(spec){
let ms=spec.map(([p,k])=>BigInt(p)**BigInt(k)),M=ms.reduce((a,b)=>a*b,1n),D=1n,G=[1n,0n],rs=[];
spec.forEach(([p,k,kind],j)=>{if(kind==="same")D*=ms[j];if(kind!=="orient")G=mul(G,gp(p,k))});
spec.forEach(([p,k,kind],j)=>{let m=ms[j],r=1n;if(kind==="sign")r=mod(-D*inv(2n,m),m);if(kind==="orient"){let [u,v]=gp(p,k),i=mod(-u*inv(v,m),m);r=mod(-D*inv(1n+i,m),m)}rs.push(r)});
let y=crt(rs,ms),w=[D+y,y],b=mul(G,w),b2=mul(mul(G,[0n,1n]),bar(w)),al=[],cl=[];
for(let j=0;j<spec.length;j++){let [p,k,kind,type]=spec[j],m=ms[j],bp=b.map(x=>mod(x,m)),bq=b2.map(x=>mod(x,m)),op=bar(bp).map(x=>mod(x,m));
if(kind==="same"&&String(bp)!==String(bq))throw Error("same");
if(kind==="sign"&&String(bp.map(x=>mod(-x,m)))!==String(bq))throw Error("sign");
if(type==="B"&&kind!=="same"||type==="R"&&kind==="sign")throw Error("spec");
let c=type==="B"?bp:kind==="orient"?bp:op;
let a=type==="A"?[0n,0n]:add(bp,kind==="orient"?bq:op);
if(N(bp)%m||N(bq)%m||N(c)%m)throw Error("isotropic");al.push(a);cl.push(c)}
const lift=rs=>[crt(rs.map(x=>x[0]),ms),crt(rs.map(x=>x[1]),ms)];
let a1=lift(al),a2=[M,0n],c=lift(cl);while([b,b2].some(z=>String(z)===String(c)))c=add(c,[M,0n]);if(String(a1)===String(a2)||N(a1)===0n)a1=add(a1,[0n,M]);
let A=[[0n,0n],a1,a2],B=[b,b2,c],r=palette(A,B,M),expected=2n*N(G)*D*D;
if(N(b)!==N(b2)||N(sub(b,b2))!==expected)throw Error("sharp");
for(let j=0;j<spec.length;j++){let [p,k,kind,type]=spec[j],m=ms[j],[u,v]=gp(p,k),i=mod(-u*inv(v,m),m);let split=([x,y])=>[mod(x+i*y,m),mod(x-i*y,m)],sa=A.map(split),sb=B.map(split);let aa=new Set(sa.map(String)),bb=new Set(sb.map(String));
if(aa.size!==(type==="A"?1:2)||bb.size!==(type==="B"?1:type==="A"&&kind==="sign"?3:2))throw Error("type "+spec[j]+" "+aa.size+" "+bb.size);
for(let h of [0,1])if(!sa.some(a=>sb.some(b=>mod(a[h]-b[h],BigInt(p))!==0n)))throw Error("minimum");
let val=N(sub(b,b2)),vcount=0;while(val%BigInt(p)===0n){val/=BigInt(p);vcount++}if(vcount!==(kind==="same"?3*k:kind==="sign"?k:0))throw Error("valuation")}
let {pal,...summary}=r;return {spec,...summary,expected:expected.toString(),A:A.map(z=>z.map(String)),B:B.map(z=>z.map(String)),M:M.toString()}}
let stress=[[[5,1,"same","B"],[13,2,"sign","A"],[101,1,"orient","R"]],[[5,2,"same","A"],[17,2,"same","B"],[109,1,"sign","A"],[113,2,"orient","A"]],[[13,3,"same","R"],[29,2,"sign","A"],[101,2,"orient","R"]],[[17,1,"same","B"],[37,3,"same","R"],[137,2,"sign","A"],[1009,1,"orient","A"]],[[5,3,"same","A"],[13,1,"same","B"],[17,2,"same","R"],[101,3,"sign","A"],[109,2,"orient","R"]]].map(sharp);
return {search,hits,rows,edges,stress,stressEdges:stress.length*9}}
console.log(JSON.stringify(run(),null,2));
