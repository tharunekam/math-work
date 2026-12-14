const fs=require("fs"),path=require("path");
function replay(rows){
const S=10n**65n,T=10n**50n, c2=n=>n*(n-1n)/2n,c3=n=>n*(n-1n)*(n-2n)/6n,min=(...xs)=>xs.reduce((a,b)=>a<b?a:b);
const fac=n=>{let t=1n;for(let i=2;i<=n;i++)t*=BigInt(i);return t};
function parts(n,max=n){if(!n)return [[]];let a=[];for(let i=1;i<=Math.min(max,n);i++)for(const p of parts(n-i,i))a.push([i,...p]);return a}
const key=x=>x.filter(v=>v>0).sort((a,b)=>b-a).join(",");
function count(q,x){let d=1n,c={};for(let v of x)c[v]=(c[v]||0)+1;for(let v of Object.values(c))d*=fac(v);return fac(q)/fac(q-x.length)/d}
function integral(rate,es){let pol=new Map([[0n,1n]]);for(let e of es){let p=new Map(pol);for(let [v,c] of pol)p.set(v+e,(p.get(v+e)||0n)-c);pol=p}let lo=0n,hi=0n;for(let [v,c] of pol){if(!c)continue;let n=c*rate*S,d=rate+v,t=n/d,rem=n%d;lo+=t-(rem<0n?1n:0n);hi+=t+(rem>0n?1n:0n)}if(hi<0n||lo>S)throw Error("probability");return [lo<0n?0n:lo,hi>S?S:hi]}
const mul=([l,h],n)=>n>=0n?[n*l,n*h]:[n*h,n*l],add=([a,b],[c,d])=>[a+c,b+d],lin=(xs,ns)=>xs.reduce((z,x,i)=>add(z,mul(x,ns[i])),[0n,0n]);
function coefficients(row){
let {r,q,extra,rates}=row,rs=Object.fromEntries(Object.entries(rates).map(([k,v])=>[k,BigInt(v)])),missing=new Set([`${r-1},1`,extra]),C=[0n,0n],F=[],G=[];
for(let x of parts(r)){let k=key(x);if(x.length===1||missing.has(k))continue;let rate=rs[k],occ=[],abs=[];for(let i=0;i<=x.length;i++){let y=x.slice();if(i===x.length)y.push(1);else y[i]++;let cs=y.map((_,j)=>key(y.map((v,l)=>v-(l===j?1:0))));if(cs.some(z=>missing.has(z)))continue;let e=cs.reduce((z,c)=>{if(!rs[c])throw Error("rate missing");return z+rs[c]},0n)-rate;if(e<=0n)throw Error("competitor");if(i===x.length)abs=Array(q-x.length).fill(e);else occ.push(e)}
if(x.length===r)for(let j=0;j<=2;j++)F.push(mul(integral(rate,occ.concat(abs.slice(0,j))),fac(r)));
else if(x.length===r-1)for(let j=0;j<=3;j++)G.push(mul(integral(rate,occ.concat(abs.slice(0,3-j))),BigInt(r-1)*fac(r)/2n));
else C=add(C,mul(integral(rate,occ.concat(abs)),count(q,x)*fac(r)/x.reduce((z,v)=>z*fac(v),1n)));
}
return {C,F,G,den:S*(BigInt(q)**BigInt(r)-BigInt(q))}
}
function cap(v,m){let h=2n*m-v;if(h<=0n)return 0n;let c=v-2n;return min((h/c)*c2(c+1n)+c2(h%c+1n),c2(m))}
function compcap(v,m){if(v<3n)return [0n,0n];let M=c2(v)-m,c=v-2n,h=2n*M,Wc=min((h/c)*c2(c)+c2(h%c),c2(M));let W=Wc-v*c2(v-1n)+2n*m*(v-2n);let Q=c3(v)-(v-2n)*M+Wc;return [W,Q]}
function signature(q,edges){let A=Array.from({length:q},()=>Array(q).fill(false)),d=Array(q).fill(0);for(let [i,j] of edges){A[i][j]=A[j][i]=true;d[i]++;d[j]++}let w=d.reduce((z,x)=>z+x*(x-1)/2,0),t=0;for(let i=0;i<q;i++)for(let j=i+1;j<q;j++)if(A[i][j])for(let k=j+1;k<q;k++)if(A[i][k]&&A[j][k])t++;return [d.filter(x=>x>0).length,edges.length,w,t]}
let exhaustive={graphs:0,noIsolates:0,strictW:0,strictT:0};
for(let v=0;v<=6;v++){let all=[];for(let i=0;i<v;i++)for(let j=i+1;j<v;j++)all.push([i,j]);for(let mask=0;mask<2**all.length;mask++){exhaustive.graphs++;let h=all.filter((_,i)=>mask&(1<<i)),co=all.filter((_,i)=>!(mask&(1<<i)));let [nz,m,w,t]=signature(v,h);if(nz!==v)continue;exhaustive.noIsolates++;let [,M,wc,tc]=signature(v,co);let V=BigInt(v),W=BigInt(w),Tr=BigInt(t);if(W!==BigInt(wc)-V*c2(V-1n)+2n*BigInt(m)*(V-2n)||Tr!==c3(V)-(V-2n)*BigInt(M)+BigInt(wc)-BigInt(tc))throw Error("complement identities");let [Wc,Tc]=compcap(V,BigInt(m)),W0=cap(V,BigInt(m)),W1=min(W0,Wc),T1=min(W1/3n,Tc);if(W>W1||Tr>T1)throw Error("complement bounds");if(W1<W0)exhaustive.strictW++;if(T1<W0/3n)exhaustive.strictT++}}
let results=[];
for(let row of rows){
let {r,q}=row,{C,F,G,den}=coefficients(row);let Q=BigInt(q),D=lin(G,[1n,-2n,1n,0n]),E=lin(G,[-1n,3n,-3n,1n]);if(D[0]<0n||E[0]<0n)throw Error("coefficient signs");
function score(v,m,w,t){[v,m,w,t]=[v,m,w,t].map(BigInt);let z=Q-v,t2=w-3n*t,t1=m*(Q-2n)-2n*t2-3n*t,t0=c3(Q)-t1-t2-t;return add(C,add(lin(F,[c2(v)-m,z*v,c2(z)]),lin(G,[t0,t1,t2,t])))}
let base=score(...row.graph),baseFloor=base[0]*T/den,baseCeil=(base[1]*T+den-1n)/den;if(String(baseFloor)!==row.lower)throw Error("baseline "+r);
let best={sig:row.graph,sc:base,kind:"pinned"},candidateCount=0;
function consider(edges,kind){let sig=signature(q,edges),sc=score(...sig);candidateCount++;if(sc[0]>best.sc[1])best={sig,sc,kind}}
for(let v=2;v<=q;v++){let sparse=[];for(let i=0;i+1<v;i+=2)sparse.push([i,i+1]);if(v%2)sparse.push([v-2,v-1]);consider(sparse,"sparse");let clique=[];for(let i=0;i<v;i++)for(let j=i+1;j<v;j++)clique.push([i,j]);consider(clique,"clique");let star=[];for(let i=1;i<v;i++)star.push([0,i]);consider(star,"star");for(let a=2;a<v;a++){let quasi=[];for(let i=0;i<a;i++)for(let j=i+1;j<a;j++)quasi.push([i,j]);for(let i=a;i<v;i++)quasi.push([0,i]);consider(quasi,"clique-tail")}}
let checked=0,improvedW=0,improvedT=0,oldFails=0,newFails=0,eq=[],unresolved=[],newMax=null;
for(let v=0n;v<=Q;v++){if(v===1n)continue;for(let m=(v+1n)/2n;m<=c2(v);m++){let W0=cap(v,m),T0=W0/3n,[Wc,Tc]=compcap(v,m),W=min(W0,Wc),t=min(W/3n,Tc);if(W<0n||t<0n)throw Error("negative cap");checked++;if(W<W0)improvedW++;if(t<T0)improvedT++;let old=score(v,m,W0,T0),fresh=score(v,m,W,t);let same=Number(v)===best.sig[0]&&Number(m)===best.sig[1]&&Number(W)===best.sig[2]&&Number(t)===best.sig[3];if(!same&&old[1]>=best.sc[0])oldFails++;if(!same&&fresh[1]>=best.sc[0]){newFails++;unresolved.push([Number(v),Number(m),Number(W),Number(t)])}else if(same)eq.push([Number(v),Number(m)]);if(!same&&(newMax===null||fresh[1]>newMax))newMax=fresh[1]}}
if(newFails||eq.length!==1)throw Error("uncertified rank "+r);
results.push({r,q,pinned:row.graph,best:{sig:best.sig,kind:best.kind,lower:String(best.sc[0]*T/den),upper:String((best.sc[1]*T+den-1n)/den)},baseFloor:String(baseFloor),baseCeil:String(baseCeil),candidateCount,checked,improvedW,improvedT,oldFails,newFails,eq,unresolved,globalCertified:true,otherUpperCeil:newMax===null?null:String((newMax*T+den-1n)/den)})
}
if(results.filter(x=>BigInt(x.best.lower)>BigInt(x.baseCeil)).length!==2)throw Error("strict improvements");
return {exhaustive,results}
}
const rows=JSON.parse(fs.readFileSync(path.join(__dirname, "occupancy-recursive-omitted-pair-profile-rate-20261214-receipt.json"),"utf8")).rows;
console.log(JSON.stringify(replay(rows),null,2));
