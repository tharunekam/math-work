function replay(data){
const assert=(b,m)=>{if(!b)throw Error(m)},mod=(x,p)=>((x%p)+p)%p;
const norm=([x,y])=>((2*x-y)**2+3*y*y)/4,dist=(a,b)=>norm([a[0]-b[0],a[1]-b[1]]);
function eg(a,b){if(b===0)return [Math.abs(a),Math.sign(a),0];let q=Math.trunc(a/b),[g,u,v]=eg(b,a-q*b);return [g,v,u-q*v]}
function minPairs(k,r){let s=Math.floor(k/r),e=k%r;return r*s*(s-1)/2+e*s}
function upper(k,D){let a=1n;for(let j=1;j<k;j++){let h=k-j,M=Math.min(j*D,h*D),u=Math.floor(M/h),v=M%h;a*=BigInt(u)**BigInt(h-v)*BigInt(u+1)**BigInt(v)}return a}
let cache=new Map;function bound(D,ps,rs,m){if(rs.some(x=>x===0))return [0,0];let key=[D,...ps,...rs,m].join(",");if(cache.has(key))return cache.get(key);let C=Math.min(D+1,m);for(let mask=1;mask<2**ps.length;mask++){let Q=1,H=1;for(let i=0;i<ps.length;i++)if(mask&(1<<i)){Q*=ps[i];H*=rs[i]}C=Math.min(C,Math.ceil((D+1)/Q)*H)}
let V=C;for(let k=2;k<=C;k++){let lo=1n;for(let i=0;i<ps.length;i++)lo*=BigInt(ps[i])**BigInt(minPairs(k,rs[i]));if(lo>upper(k,D)){V=k-1;break}}
let result=[C,V];cache.set(key,result);return result}
const sum=(a,b)=>a+b;
let summary={cases:0,mixedEdges:0,primitive:0,subperiod:0,allPrimesActive:0,allPrimesBelowDiameter:0,targetPairs:0,actualCollisionPairs:0,strictVandermonde:0,strictEnergyDirections:0,crtCapacitySum:0,vandermondeCapacitySum:0,actualCapSum:0},rows=[];
function run(x,witness=false){
const {A,B,ps,roots,sets,n}=x,rad=x.radius2,masks=sets.map(z=>z.map(a=>new Set(a)));
let seen=new Set([...A,...B].map(z=>z.join(",")));assert(A.length===n&&B.length===n&&seen.size===2*n,"size");
let good=z=>ps.every((p,i)=>masks[i][0].has(mod(z[0]+roots[i][0]*z[1],p))!==masks[i][1].has(mod(z[0]+roots[i][1]*z[1],p)));
assert([...A,...B].every(good),"mask");
let actualRadius=Math.max(...[...A,...B].map(norm));assert(witness?actualRadius<=rad:actualRadius===rad,"radius");
let K=new Set,energyA=0,energyB=0;for(let a of A){let h=new Map;for(let b of B){let L=dist(a,b);K.add(L);h.set(L,(h.get(L)||0)+1)}energyA+=[...h.values()].map(v=>v*v).reduce(sum,0)}for(let b of B){let h=new Map;for(let a of A){let L=dist(a,b);h.set(L,(h.get(L)||0)+1)}energyB+=[...h.values()].map(v=>v*v).reduce(sum,0)}
assert([...K].sort((a,b)=>a-b).join(",")===x.palette.join(","),"palette");let g=[...K].reduce((a,b)=>eg(a,b)[0],0);
let result={si:x.si,seed:x.seed,kind:x.kind,n,K:K.size,energyA,energyB,dirs:[]};
for(let [pins,targets,E] of [[A,B,energyA],[B,A,energyB]]){let crt=0,vand=0,real=0,strict=0,pairCount=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
const b=targets[i],c=targets[j],dx=b[0]-c[0],dy=b[1]-c[1],a=2*dx-dy,e=2*dy-dx,h=norm(b)-norm(c);let [g,u,v]=eg(a,e),count=0;for(let p of pins)if(dist(p,b)===dist(p,c))count++;
let cap=[0,0];
if(h%g===0){let z0=[u*h/g,v*h/g],w=[e/g,-a/g],W=norm(w),D=Math.floor(Math.sqrt(4*rad/W));while((D+1)**2*W<=4*rad)D++;while(D*D*W>4*rad)D--;let rs=ps.map((p,k)=>{let c=0;for(let t=0;t<p;t++){let z=[mod(z0[0]+t*w[0],p),mod(z0[1]+t*w[1],p)];if(masks[k][0].has(mod(z[0]+roots[k][0]*z[1],p))!==masks[k][1].has(mod(z[0]+roots[k][1]*z[1],p)))c++}return c});cap=bound(D,ps,rs,n);if(witness&&targets===B)result.witness={D,rs,untruncated:bound(D,ps,rs,D+1),lo3:ps.reduce((a,b)=>a*b,1),upper3:String(upper(3,D)),count}}
assert(count<=cap[1]&&cap[1]<=cap[0],"bad cap");crt+=cap[0];vand+=cap[1];real+=count;strict+=+(cap[1]<cap[0]);pairCount++;
}
assert(E===n*n+2*real,"energy");assert(K.size*E>=n*n*n,"Cauchy");result.dirs.push({pairCount,crt,vand,real,strict});if(!witness){summary.targetPairs+=pairCount;summary.actualCollisionPairs+=real;summary.strictVandermonde+=strict;summary.strictEnergyDirections+=+(vand<crt);summary.crtCapacitySum+=crt;summary.vandermondeCapacitySum+=vand;summary.actualCapSum+=real}
}
if(!witness){summary.cases++;summary.mixedEdges+=n*n;summary.primitive+=+(g===1);summary.subperiod+=+(4*rad<x.P);summary.allPrimesActive+=+ps.every(p=>[...K].some(L=>L%p===0));summary.allPrimesBelowDiameter+=+ps.every(p=>p*p<=4*rad)}
return result}
for(let x of data.rows)rows.push(run(x));
const ps=[7,13,19,31,37],roots=ps.map(p=>Array.from({length:p},(_,i)=>i).filter(i=>mod(i*i+i+1,p)===0)),w={A:[[0,0],[1,0]],B:[[0,1],[-1,-1]],n:2,ps,roots,sets:roots.map(z=>[[z[0],0],[z[0],1]]),radius2:1225,palette:[1,3]};let witness=run(w,true);
return {summary,rows,witness};
}
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
