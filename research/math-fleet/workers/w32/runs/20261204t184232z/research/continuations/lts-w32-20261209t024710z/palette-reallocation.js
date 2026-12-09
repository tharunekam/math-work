function optimize(src){
const P=src.primes,q=src.q,words=[];for(let w=0;w<64;w++){let x=0,y=0;for(let i=0;i<6;i++)if(i<3)x^=(w>>i)&1;else y^=(w>>i)&1;if(!x&&!y)words.push(w)}
const N=a=>a[0]*a[0]+a[1]*a[1],mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],key=a=>a.join(","),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)},mod=(x,m)=>(x%m+m)%m;
const type=z=>P.map(p=>z.every(x=>x%p[0]===0)?2:mod(z[0]*p[1]+z[1]*p[2],p[0])===0?0:1).join("");
const d=(a,b)=>{let x=a[0]-b[0],y=a[1]-b[1],k=x*x+y*y;if(!Number.isSafeInteger(k)||!k)throw Error("range");return k};
function candidate(c,mode,h){
let map=new Map();for(let j=0;j<words.length;j++){let w=words[j],F=mode==="primitive"?[]:[mod(j+c,3),3+mod(Math.floor(j/3)+c,3)],g=P.reduce((a,p,i)=>mul(a,F.includes(i)?[p[0],0]:[p[1],(w>>i&1)?-p[2]:p[2]]),[1,0]),arr=[];
for(let x=-16;x<=16;x++)for(let y=-16;y<=16;y++)if(mod(x+y,2)===c&&gcd(x*x+y*y,q)===1){let z=mul(g,[x,y]);arr.push(z)}
arr.sort((a,b)=>N(a)-N(b)||a[0]-b[0]||a[1]-b[1]);for(let z of arr.slice(0,8*h))map.set(key(z),z)}
return [...map.values()]
}
function run(base){
let n=base.n,h=n/16,A=base.A.map(z=>z.slice()),B=base.B.map(z=>z.slice()),AB=[A,B],pool=[0,1].map(c=>candidate(c,base.mode,h)),C=new Map(),types=[new Map(),new Map()],used=[new Set(A.map(key)),new Set(B.map(key))];
for(let c=0;c<2;c++)for(let z of AB[c]){let t=type(z);types[c].set(t,(types[c].get(t)||0)+1)}
for(let a of A)for(let b of B){let k=d(a,b);C.set(k,(C.get(k)||0)+1)}
let trace=[C.size],accepted=0,tested=0,cap=2*h;
let seed=2349871+n;function rng(m){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return (seed>>>0)%m}
for(let sweep=0;sweep<6;sweep++){
for(let c=0;c<2;c++){
let U=AB[c],V=AB[1-c];for(let iter=0;iter<n;iter++){
// Choose a point with many labels globally unique among 8 randomly sampled candidates.
let ix=0,score=-1;for(let k=0;k<8;k++){let i=rng(n),S=new Map();for(let b of V){let x=d(U[i],b);S.set(x,(S.get(x)||0)+1)}let w=[...S].filter(([k,v])=>C.get(k)===v).length;if(w>score){score=w;ix=i}}
let old=U[ix],t0=type(old),rem=new Map();for(let b of V){let k=d(old,b);rem.set(k,(rem.get(k)||0)+1)}
let loss=0;for(let [k,v] of rem)if(C.get(k)===v)loss++;
let best=0,bestZ=null,bestAdd=null;
for(let i=0;i<40;i++){let z=pool[c][rng(pool[c].length)],kz=key(z);if(used[c].has(kz)||used[1-c].has(kz))continue;let t=type(z);if(t!==t0&&(types[c].get(t)||0)>=cap)continue;let add=new Map();for(let b of V){let k=d(z,b);add.set(k,(add.get(k)||0)+1)}let newLabels=0;for(let k of add.keys())if((C.get(k)||0)-(rem.get(k)||0)===0)newLabels++;let gain=loss-newLabels;tested++;if(gain>best){best=gain;bestZ=z;bestAdd=add}}
if(bestZ){let before=C.size;for(let [k,v] of rem){let x=C.get(k)-v;if(x)C.set(k,x);else C.delete(k)}for(let [k,v] of bestAdd)C.set(k,(C.get(k)||0)+v);if(C.size!==before-best)throw Error("delta");used[c].delete(key(old));used[c].add(key(bestZ));types[c].set(t0,types[c].get(t0)-1);let t=type(bestZ);types[c].set(t,(types[c].get(t)||0)+1);U[ix]=bestZ;accepted++;trace.push(C.size)}
}
}}
let g=0,minPin=n,maxPin=0,eLo=0,T=Math.max(...A.concat(B).map(z=>N(z)/q));let actual=new Map();for(let a of A){let f=new Map();for(let b of B){let k=d(a,b);actual.set(k,(actual.get(k)||0)+1);g=gcd(g,k);if(!P.slice(0,3).some(p=>k%p[0]===0)||!P.slice(3).some(p=>k%p[0]===0))throw Error("coverage");if(q/gcd(q,k)<=T)eLo++;f.set(k,(f.get(k)||0)+1)}minPin=Math.min(minPin,f.size);maxPin=Math.max(maxPin,...f.values())}
if(actual.size!==C.size||[...actual].some(([k,v])=>C.get(k)!==v)||g!==1||new Set(A.concat(B).map(key)).size!==2*n||A.concat(B).some(z=>N(z)%q))throw Error("final");
return {n,mode:base.mode,baseline:base.K,K:C.size,gcd:g,T,maxType:Math.max(...types.flatMap(t=>[...t.values()])),cap,accepted,tested,trace,minPin,maxPin,eLo,A,B};
}
return {q,primes:P,results:src.results.map(run)};
}
const fs=require('fs');
console.log(JSON.stringify(optimize(JSON.parse(fs.readFileSync(__dirname+'/paired-block-search.json','utf8'))),null,2));
