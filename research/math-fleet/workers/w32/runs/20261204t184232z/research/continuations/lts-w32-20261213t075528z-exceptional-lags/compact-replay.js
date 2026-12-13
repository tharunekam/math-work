function replay(){
const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],times=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]],minus=(x,y)=>[x[0]-y[0],x[1]-y[1]],abs2=x=>x[0]**2+x[1]**2;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
let all=[],res=[];
for(const [name,C] of [["prior",[[0,0],[-93,10],[-93,-10]]],["triangle",[[0,0],[1,0],[0,1]]]]){
let D=[...new Map(C.flatMap(x=>C.map(y=>{let d=minus(x,y);return [String(d),d]}))).values()];
let diff=C.map(x=>C.map(y=>D.findIndex(d=>String(d)===String(minus(x,y)))));
for(let k=1;k<=6;k++){
let n=3**k,AW=[],BW=[];
for(let i=0;i<n;i++){let a=[],t=i;for(let j=0;j<k;j++){a.push(t%3);t=Math.floor(t/3)}let parity=a.filter(x=>x!==0).length%2;AW.push([...a,parity]);BW.push([...a,1-parity])}
let cache=new Map(),sigIDs=new Map(),ids=new Int32Array(n*n);
for(let i=0;i<n;i++)for(let j=0;j<n;j++){
let dw=AW[i].map((a,t)=>diff[a][BW[j][t]]);let code=dw.reduceRight((v,c)=>7*v+c,0),id=cache.get(code);
if(id===undefined){let z=dw.map(t=>D[t]),s=[];for(let lag=0;lag<=k;lag++){let c=[0,0];for(let t=0;t+lag<=k;t++)c=plus(c,times(z[t+lag],[z[t][0],-z[t][1]]));s.push(...c)}let sig=String(s);id=sigIDs.get(sig);if(id===undefined){id=sigIDs.size;sigIDs.set(sig,id)}cache.set(code,id)}
ids[i*n+j]=id;
}
for(let g of [[2,1],[3,2],[4,1]]){
let p=abs2(g),h=[g[0],-g[1]],hp=[[1,0]];for(let t=1;t<=k;t++)hp.push(times(hp[t-1],h));
function point(a){let v=C[a[k]];for(let t=k-1;t>=0;t--)v=plus(times(v,g),times(C[a[t]],hp[k-t]));return v}
let A=AW.map(point),B=BW.map(point),distinct=new Set(A.concat(B).map(String)).size;if(distinct!==2*n){all.push({name,k,P:String(p),n,valid:false,distinct});continue}
let gg=0,ma=0,mb=0,mw=1e9,rd=0,cd=0,er=0,ec=0,md=0,global=new Set(),f2a=new Map(),W=abs2(C[1])*p**k;
let col=Array.from({length:n},()=>new Map()),cf=Array.from({length:n},()=>new Set());
for(let i=0;i<n;i++){
let row=new Map(),rf=new Set();
for(let j=0;j<n;j++){let L=abs2(minus(A[i],B[j])),id=ids[i*n+j];if(!Number.isSafeInteger(L)||!L)throw Error("not positive safe");if(f2a.has(id)&&f2a.get(id)!==L)throw Error("formal map");f2a.set(id,L);global.add(L);row.set(L,1+(row.get(L)||0));rf.add(id);col[j].set(L,1+(col[j].get(L)||0));cf[j].add(id);gg=gcd(gg,L)}
let d=rf.size-row.size;rd+=d;er+=+(d>0);md=Math.max(md,d);ma=Math.max(ma,...row.values());mw=Math.min(mw,row.get(W)||0)}
for(let j=0;j<n;j++){let d=cf[j].size-col[j].size;cd+=d;ec+=+(d>0);md=Math.max(md,d);mb=Math.max(mb,...col[j].values());mw=Math.min(mw,col[j].get(W)||0)}
all.push({name,k,P:String(p),n,valid:true,edges:n*n,K:global.size,formalK:sigIDs.size,globalDeficit:sigIDs.size-global.size,rowsDef:rd,colsDef:cd,extraRows:er,extraCols:ec,maxDef:md,maxFiberA:ma,maxFiberB:mb,minDesignated:mw,gcd:String(gg),subperiod:A.concat(B).every(v=>abs2(v)<p**(2*k))})
}
}
for(let [a,b] of [[2,1],[3,2],[4,1]])for(let L of [1,2]){let p=a*a+b*b,q=p**L,root=-1;for(let u=0;u<q;u++)if((u*u+1)%q===0&&(a-b*u)%p===0){root=u;break}if(root<0)throw Error("root");
let mod=x=>(x%q+q)%q;let g=mod(a+b*root),h=mod(a-b*root),v=new Set();if(L===1){for(let d of D)v.add(mod(d[0]+d[1]*root))}else{for(let d of D)for(let e of D)v.add(mod((d[0]+d[1]*root)*h+(e[0]+e[1]*root)*g))}
res.push({name,P:String(p),L,residueCount:v.size,root})}}
return {results:all,residues:res}
}
console.log(JSON.stringify(replay(),null,2));
