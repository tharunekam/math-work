function experiment(){
const sets=[[5,13,17,29,37,41],[5,13,17,101,109,113],[13,17,29,181,193,197]];
const sizes=[16,32,64,128,256], code=[[0,0,0],[0,1,1],[1,0,1],[1,1,0]];
const mod=(a,p)=>((a%p)+p)%p, gcd=(a,b)=>b?gcd(b,a%b):a, norm=(x,y)=>x*x+y*y;
function mul(a,b){return [a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]]}
function prime(p,sign){for(let a=1;a*a<p;a++){let d=Math.sqrt(p-a*a);if(Number.isInteger(d)){let g=[a,sign*d];for(let z=1;z<p;z++)if(mod(z*z+1,p)===0&&mod(a+z*g[1],p)===0)return [g,z]}}throw Error("prime")}
function crt(ps,ls){let v=0,M=1;for(let i=0;i<ps.length;i++){let p=ps[i],k=0;while(mod(v+M*k,p)!==ls[i])k++;v+=M*k;M*=p}return v}
function dist(a,b){return norm(a[0]-b[0],a[1]-b[1])}
function histogram(A,B){let h=new Map();for(let a of A)for(let b of B){let d=dist(a,b);if(!Number.isSafeInteger(d)||d===0)throw Error("invalid distance");h.set(d,(h.get(d)||0)+1)}return h}
function primitive(h){let g=0;for(let d of h.keys())g=gcd(g,d);return g===1}
function pools(ps,n,trial,mode){
let G=[1,0],rs=[],vals=[],P=ps.reduce((a,b)=>a*b,1);
for(let i=0;i<ps.length;i++){let [g,r]=prime(ps[i],((trial>>i%3)&1)?-1:1);G=mul(G,g);rs.push(r);let off=mod(trial*(i+1)*7,ps[i]), delta=trial===0?1:1+mod(trial*(i+3)*3,ps[i]-1);vals.push([off,mod(off+delta,ps[i])])}
if(norm(...G)!==P)throw Error("norm");
let A=[],B=[],L=Math.ceil(Math.sqrt(n/16)*3)+5;
for(let u=0;u<4;u++)for(let v=0;v<4;v++){
let tag=code[u].concat(code[v]),x=crt(ps,tag.map((t,i)=>vals[i][t]));
let i0=Math.round(-x*G[0]/P),j0=Math.round(x*G[1]/P);
let key=4*u+v;
for(let i=-L;i<=L;i++)for(let j=-L;j<=L;j++){
let [dx,dy]=mul(G,[i+i0,j+j0]);let a=[x+dx,dy,key];for(let k=0;k<6;k++)if(mod(a[0]+rs[k]*a[1],ps[k])!==vals[k][tag[k]])throw Error("CRT");
let side=mode===0?(a[0]>0||(a[0]===0&&a[1]>0)):mod(i+i0+j+j0,2)===0;
(side?A:B).push(a);
}}
let sort=(a,b)=>norm(a[0],a[1])-norm(b[0],b[1])||a[0]-b[0]||a[1]-b[1];
A.sort(sort);B.sort(sort);
function select(pool){let first=[],seen=new Set();for(let a of pool)if(!seen.has(a[2])){first.push(a);seen.add(a[2])}if(first.length!==16)throw Error("missing tag");let chosen=new Set(first);for(let a of pool){if(first.length===n)break;if(!chosen.has(a)){first.push(a);chosen.add(a)}}return [first,pool.filter(a=>!chosen.has(a)).slice(0,3*n)]}
let [a,ap]=select(A),[b,bp]=select(B);return {ps,rs,vals,G,P,trial,mode,A:a,B:b,ap,bp};
}
function optimize(s,steps){let {A,B,ap,bp}=s,h=histogram(A,B);let state=1234567+s.trial*123+s.mode*7+A.length;
function rng(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return state%n}
let start=h.size,accepted=0;
for(let k=0;k<steps;k++){
let side=rng(2),C=side?B:A,D=side?A:B,pool=side?bp:ap,i=rng(C.length),j=rng(pool.length),old=C[i],nw=pool[j];
if(old[2]!==nw[2]&&C.filter(a=>a[2]===old[2]).length===1)continue;
let before=h.size;
function alter(a,sig){for(let b of D){let d=dist(a,b),v=(h.get(d)||0)+sig;if(v===0)h.delete(d);else h.set(d,v)}}
alter(old,-1);alter(nw,1);
if(h.size<before&&primitive(h)){C[i]=nw;pool[j]=old;accepted++}else{alter(nw,-1);alter(old,1)}
}
return {start,end:h.size,accepted};
}
const seedSummary=[],winners=[];
for(let ps of sets)for(let n of sizes){
let best=null;
for(let trial=0;trial<4;trial++)for(let mode=0;mode<2;mode++){
let s=pools(ps,n,trial,mode),h=histogram(s.A,s.B),prim=primitive(h);seedSummary.push({ps,n,trial,mode,palette:h.size,primitive:prim});if(prim&&(!best||h.size<best.seed)){best={...s,seed:h.size}}}
if(!best)continue;
let stats=optimize(best,2500),h=histogram(best.A,best.B);
if(h.size!==stats.end||!primitive(h))throw Error("optim mismatch");
delete best.ap;delete best.bp;
winners.push({...best,n,stats,palette:[...h].sort((a,b)=>a[0]-b[0])});
}
return {seedSummary,winners};
}
console.log(JSON.stringify(experiment()));
