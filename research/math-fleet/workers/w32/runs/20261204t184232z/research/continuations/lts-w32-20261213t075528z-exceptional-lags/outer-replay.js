function replayOuter(rows){
const mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],add=([x,y],[u,v])=>[x+u,y+v],N=([x,y])=>x*x+y*y,sub=([x,y],[u,v])=>[x-u,y-v],gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const C=[[0n,0n],[1n,0n],[0n,1n]],local=[];
for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){let j=a+3*b+9*c,z=add(add(mul(C[a],[3n,-4n]),mul(C[b],[5n,0n])),mul(C[c],[3n,4n]));local[j]={z,parity:([a,b,c].filter(x=>x!==0).length%2)}}
let result=[];
for(let row of rows){let m=row.m,n=27**m,g=row.factors.map(x=>x.map(BigInt)).reduce(mul,[1n,0n]),h=[g[0],-g[1]],P=N(g),hp=[[1n,0n]];for(let j=1;j<=m;j++)hp.push(mul(hp[j-1],h));
let A=[],B=[],words=[],good=[];
function evalWord(w,anchor){let z=anchor;for(let j=m-1;j>=0;j--)z=add(mul(z,g),mul(local[w[j]].z,hp[m-j]));return z}
for(let i=0;i<n;i++){let w=[],t=i;for(let j=0;j<m;j++){w.push(t%27);t=Math.floor(t/27)}let par=w.reduce((s,x)=>s^local[x].parity,0),anchor=row.anchorMode==="unit"?[1n,0n]:[3n,-4n],zero=[0n,0n];A.push(evalWord(w,par?anchor:zero));B.push(evalWord(w,par?zero:anchor));words.push(w);good.push(w.filter(x=>x===5||x===16).length)}
if(new Set(A.concat(B).map(String)).size!==2*n)throw Error("distinct");
let target=13n*P**BigInt(m),labels=new Set(),gg=0n,countsA=0,countsB=0,ma=0,mb=0,minGood=Infinity,primeChecks=0,cols=Array.from({length:n},()=>new Map()),ps=row.factors.map(x=>N(x.map(BigInt)));
for(let i=0;i<n;i++){let pin=new Map();for(let j=0;j<n;j++){let L=N(sub(A[i],B[j]));labels.add(L);gg=gcd(gg,L);pin.set(L,(pin.get(L)||0)+1);cols[j].set(L,(cols[j].get(L)||0)+1);
let wa=words[i],wb=words[j],sp=[];for(let t=0;t<m;t++)if(wa[t]!==wb[t])sp.push(t);if(wa.reduce((s,x)=>s^local[x].parity,0)===wb.reduce((s,x)=>s^local[x].parity,0))sp.push(m);let expected=m-(sp[sp.length-1]-sp[0]);for(let p of ps){let v=0,z=L;while(z%p===0n){z/=p;v++}if(v!==expected)throw Error("valuation");primeChecks++}}
ma=Math.max(ma,...pin.values());if(good[i]){let got=pin.get(target)||0;countsA+=got;minGood=Math.min(minGood,got);if(got<2*good[i])throw Error("A target")}}
for(let j=0;j<n;j++){mb=Math.max(mb,...cols[j].values());if(good[j]){let got=cols[j].get(target)||0;countsB+=got;minGood=Math.min(minGood,got);if(got<2*good[j])throw Error("B target")}}
let designated=0;for(let i=0;i<n;i++)for(let t=0;t<m;t++){let d=words[i][t],targets=d===5?[16,13]:d===16?[5,8]:[];for(let e of targets){let j=i+(e-d)*27**t;if(N(sub(A[i],B[j]))!==target||N(sub(B[i],A[j]))!==target)throw Error("explicit witness");designated+=2}}
result.push({m,n,anchorMode:row.anchorMode,P:String(P),K:labels.size,gcd:String(gg),subperiod:A.concat(B).every(z=>N(z)<P**BigInt(2*m)),maxA:ma,maxB:mb,goodPinsPerColor:good.filter(Boolean).length,guaranteedSelectedEdgesBoth:designated,actualSelectedEdgesA:countsA,actualSelectedEdgesB:countsB,minGood,checkedEdges:n*n,primeChecks})}
return result}
const fs=require('fs');
const rows=JSON.parse(fs.readFileSync(process.argv[2]||'outer-transport.json','utf8')).rows;
console.log(JSON.stringify(replayOuter(rows),null,2));
