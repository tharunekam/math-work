// Node.js, exact safe integer arithmetic in these fixed ranges.
const blocks=[[7,13,19],[31,37,43]], P=blocks.flat().reduce((a,b)=>a*b,1), M=1729,N=P/M;
const mod=(a,p)=>((a%p)+p)%p, gcd=(a,b)=>b?gcd(b,a%b):a;
function crt(a,m,b,p){let k=0;while((a+m*k)%p!==b)k++;return a+m*k;}
function block(B){let rows=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(j!==i){const t=[i,j,3-i-j];let a=[0],m=1;for(let l=0;l<3;l++){const p=B[l],rs=Array.from({length:p-1},(_,i)=>i+1).filter(r=>mod(r*r+3+3*r*(t[l]-1),p)===0);a=a.flatMap(x=>rs.map(r=>crt(x,m,r,p)));m*=p;}rows.push(...a);}return rows;}
const ratios=block(blocks[0]).flatMap(x=>block(blocks[1]).map(y=>crt(x,M,y,N)));
if(ratios.length!==2304||new Set(ratios).size!==2304)throw Error("CRT count");
function spectrum(A,B){return A.flatMap(a=>B.flatMap(b=>{let d=a*a+3*b*b;return [d-3*a*b,d,d+3*a*b]}))}
function search(L){
const adj=new Map(),pairs=new Map();let edges=0,wedges=0,rectangles=0,primitive=0,best=null,best3=null,rect3=0,prim3=0,maxCommon=0,hist={},min=null;
for(let b=1;b<=L;b++){if(gcd(b,P)!==1)continue;const ns=[];for(const r of ratios){const a=r*b%P;if(a>0&&a<=L)ns.push(a)}ns.sort((a,b)=>a-b);if(ns.length)adj.set(b,ns);edges+=ns.length;
for(const a of ns){const ds=spectrum([a],[b]);if(ds.reduce(gcd,0)===1&&(!min||Math.max(a*a,3*b*b)<min.R2))min={a,b,R2:Math.max(a*a,3*b*b),ds};}
for(let i=0;i<ns.length;i++)for(let j=i+1;j<ns.length;j++){wedges++;const x=ns[i],y=ns[j],key=x*L+y;if(!pairs.has(key))pairs.set(key,[]);const prev=pairs.get(key);for(const c of prev){rectangles++;let ds=spectrum([x,y],[c,b]);if(ds.reduce(gcd,0)===1){primitive++;let k=new Set(ds).size;hist[k]=(hist[k]||0)+1;if(!best||k<best.k)best={A:[x,y],B:[c,b],k,ds};}}prev.push(b);maxCommon=Math.max(maxCommon,prev.length)}}
for(const [key,bs] of pairs){if(bs.length<3)continue;const y=(key-1)%L+1,x=(key-y)/L;for(let i=0;i<bs.length;i++)for(let j=i+1;j<bs.length;j++)for(let k=j+1;k<bs.length;k++){const B=[bs[i],bs[j],bs[k]];for(const z of adj.get(B[0]))if(z>y&&adj.get(B[1]).includes(z)&&adj.get(B[2]).includes(z)){rect3++;const A=[x,y,z],ds=spectrum(A,B);if(ds.reduce(gcd,0)===1){prim3++;const d=new Set(ds).size;if(!best3||d<best3.k)best3={A,B,k:d,ds}}}}}
return {L,edges,wedges,rectangles,primitive,hist,best,rect3,prim3,best3,maxCommon,nonempty:adj.size,min};}
function perms(a){return a.length===0?[[]]:a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(y=>[x,...y]));}
const ps=perms([1,2,3,4,5]).map(p=>[0,...p]);let hist={},max=0;
for(let code=1;code<6**5;code++){let a=[0],c=code;for(let i=0;i<5;i++){a.push(c%6);c=Math.floor(c/6);}let k=0;for(const p of ps){let mask=0;for(let i=0;i<6;i++)mask|=1<<((p[i]+a[i])%6);if(mask===63)k++;}hist[k]=(hist[k]||0)+1;max=Math.max(max,k);}
function match(s){if(!s.length)return [[]];let a=s[0];return s.slice(1).flatMap(b=>match(s.filter(x=>x!==a&&x!==b)).map(x=>[[a,b],...x]));}
let gaps={};for(let M of match([0,1,2,3,4,5])){let g=M.map(([a,b])=>Math.min(b-a,6-b+a)).sort().join("");gaps[g]=(gaps[g]||0)+1;}
console.log(JSON.stringify({P,ratios:ratios.length,hist,max,gaps,search:[1000,5000,20000,50000].map(search)},null,2));