import {readFileSync} from "node:fs";
const palette=[1,3,4,7,9,12,13];
const norm=(x,y)=>x*x+x*y+y*y;
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const frac=(n,d)=>{let g=gcd(n,d);return [n/g,d/g].join("/");};
function extend(entry) {
 const old=entry.points.map(r=>r.map(Number)),count=palette.map(q=>entry.census[q]);
 if(count[0]>29)return {short:count[0],skipped:true};
 const oldSet=new Set(old.map(([x,y])=>[x,y,1].join()));
 const candidates=new Map(),tested=new Set();
 for(let i=0;i<15;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++){
  const [a,b]=old[i],[c,d]=old[j],[e,f]=old[k];
  const m=2*(c-a)+(d-b),n=(c-a)+2*(d-b),p=2*(e-a)+(f-b),q=(e-a)+2*(f-b);
  const det=m*q-p*n;if(!det)continue;
  for(const ai of palette)for(const bj of palette)for(const ck of palette){
   const u=ai-bj-norm(a,b)+norm(c,d),v=ai-ck-norm(a,b)+norm(e,f);
   let X=u*q-v*n,Y=m*v-p*u,Z=det;
   const g=gcd(gcd(X,Y),Z)*(Z<0?-1:1);X/=g;Y/=g;Z/=g;
   const id=[X,Y,Z].join();
   if(oldSet.has(id)||tested.has(id))continue;tested.add(id);
   let exceptional=null,cost=0,okay=true;const counts=Array(7).fill(0);
   for(const [x,y] of old){
    const D=norm(X-Z*x,Y-Z*y),idx=palette.indexOf(D/(Z*Z));
    if(idx>=0)counts[idx]++;
    else {
     const val=frac(D,Z*Z);if(D<=13*Z*Z||exceptional&&exceptional!==val||++cost>4){okay=false;break;}
     exceptional=val;
    }
   }
   if(okay&&count.every((v,i)=>v+counts[i]<=29))candidates.set(id,{X,Y,Z,exceptional,cost,counts});
  }
 }
 const maxLine=Math.max(...old.flatMap((a,i)=>old.slice(0,i).map(b=>old.filter(c=>(a[0]-b[0])*(c[1]-b[1])===(a[1]-b[1])*(c[0]-b[0])).length)));
 if(maxLine>=11)throw Error("noncollinear anchors required");
 if(candidates.size>=4)throw Error("four additions require a joint test");
 return {short:count[0],maxLine,tested:tested.size,candidates:candidates.size};
}
const data=JSON.parse(readFileSync(process.argv[2],"utf8"));
if(data.sets.length!==15)throw Error("expected fifteen lattice models");
console.log(JSON.stringify(data.sets.map(extend),null,2));
