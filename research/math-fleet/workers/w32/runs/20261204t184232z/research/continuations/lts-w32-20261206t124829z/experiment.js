// node experiment.js; exact integers throughout these finite scopes
function experiment(){
const mod=(x,p)=>((x%p)+p)%p, gcd=(a,b)=>b?gcd(b,a%b):a;
const inv=(a,p)=>{let x=1;while(mod(a*x,p)!==1)x++;return x};
const root=p=>{for(let r=1;r<p;r++)if(r*r%p===p-1)return r;throw Error("not split")};
const cases=[];
for(const blocks of [[[5,13,17],[29,37,41]],[[5,13,29],[37,41,53]],[[13,17,29],[53,61,73]]])for(let trial=0;trial<4;trial++){
const slots=blocks.map((block,k)=>block.map((p,j)=>({p,r:root(p),offset:mod((trial+1)*13+(j+1)*7+k*11,p)})));
function tags(block,endpoint){
if(endpoint)return [0,1].map(v=>block.map(s=>({...s,v:mod(s.offset+v,s.p)})));
const out=[];for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)out.push([{...block[i],v:block[i].offset},{...block[j],v:mod(block[j].offset+1,block[j].p)}]);return out;
}
function cosets(a,b){
return tags(slots[0],a).flatMap(u=>tags(slots[1],b).map(v=>{
const t=u.concat(v);let M=t.reduce((z,s)=>z*s.p,1),c=0,d=0;
for(const s of t){const m=M/s.p,e=m*inv(m%s.p,s.p);c=mod(c+e*s.v,M);d=mod(d-e*s.r,M)}
return {M,c,d};
}));
}
function nearest(cosets,n){
for(let R=64;R<=65536;R*=2){let out=new Map();
for(const {M,c,d} of cosets)for(let x=-R;x<=R;x++){let Y=Math.floor(Math.sqrt(R*R-x*x));let y=mod(c+d*x+Y,M)-Y;for(;y<=Y;y+=M)out.set(x+","+y,[x,y]);}
if(out.size>=n){let a=[...out.values()].sort((u,v)=>u[0]**2+u[1]**2-v[0]**2-v[1]**2||u[0]-v[0]||u[1]-v[1]);return {R,points:a.slice(0,n)}}
}throw Error("radius budget");
}
let L=nearest(cosets(true,false),128),R=nearest(cosets(false,true),128);
for(const n of [16,32,64,128]){
let A=L.points.slice(0,n),B=R.points.slice(0,n),h=new Map(),g=0,covered=0;
for(const a of A)for(const b of B){let d=(a[0]-b[0])**2+(a[1]-b[1])**2;if(!d)throw Error("overlap");h.set(d,(h.get(d)||0)+1);g=gcd(g,d);if(blocks.every(bl=>bl.some(p=>d%p===0)))covered++}
let hh=new Map(),gg=0n,cc=0;
for(const a of A)for(const b of B){let x=BigInt(a[0]),y=BigInt(a[1]),u=BigInt(b[0]),v=BigInt(b[1]);let d=x*x+y*y+u*u+v*v-2n*(x*u+y*v);hh.set(Number(d),(hh.get(Number(d))||0)+1);gg=gcd(gg,d);if(slots.every(bl=>bl.some(s=>mod(a[1]+s.r*a[0]-b[1]-s.r*b[0],s.p)===0)))cc++}
if(h.size!==hh.size||[...h].some(([d,m])=>hh.get(d)!==m)||BigInt(g)!==gg||cc!==covered||covered!==n*n)throw Error("recount disagreement "+JSON.stringify({blocks,trial,n,covered,cc,g,gg:String(gg)}));
cases.push({blocks,trial,n,A,B,radii:[L.R,R.R],palette:h.size,gcd:g,covered,histogram:[...h].sort((a,b)=>a[0]-b[0])});
}
}return cases;
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(experiment()));
