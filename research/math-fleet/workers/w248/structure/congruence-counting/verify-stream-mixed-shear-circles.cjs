'use strict';
const {execFileSync}=require('node:child_process');
const fs=require('node:fs');
function literalCircle(n){
 const key=(a,b,c,d)=>((a*n+b)*n+c)*n+d,neg=a=>a?n-a:0;
 const I=key(1,0,0,1),D=new Map([[I,0]]);let front=[I],h=0;
 while(front.length){const next=[];for(const v of front){let u=v;const d=u%n;u=Math.floor(u/n);const c=u%n;u=Math.floor(u/n);const b=u%n,a=Math.floor(u/n);
  for(const x of [key(b,neg(a),d,neg(c)),key(neg(b),a,neg(d),c),key(a,(a+b)%n,c,(c+d)%n),key(a,(n+b-a)%n,c,(n+d-c)%n)])if(!D.has(x)){D.set(x,h+1);next.push(x);}
 }front=next;h++;}
 return {n,size:D.size,diameter:h-1,positive:Array.from({length:n},(_,e)=>D.get(key(1,e,0,1))),negative:Array.from({length:n},(_,e)=>D.get(key(n-1,neg(e),0,n-1)))};
}
function check(z,p,q){let mixed=0,splits=0;const {n,cap}=z,at=d=>d<=cap?d:-1;
 for(let k=0;k<n;k++){const e=Math.min(k,n-k),v=z.mixed[e]<0?Infinity:z.mixed[e];
  if(at(Math.min(e,v))!==at(p[k])||at(Math.min(e+2,v))!==at(q[k]))throw Error('physical circle mismatch '+[n,cap,k,v,p[k],q[k]]);
  if(v<=cap)mixed++;if(p[k]!==q[k])splits++;
 }return {n,cap,A:z.smallerRadius,B:z.largerRadius,cyclicExponents:n,mixed,splits};}
function run(bin,large){const checks=[];for(let n=4;n<=60;n++){const g=literalCircle(n);for(const cap of [g.diameter-2,g.diameter+1]){const A=Math.max(2,Math.floor(cap/2)-(n%3));const z=JSON.parse(execFileSync(bin,[n,cap,A].map(String),{encoding:'utf8'}));checks.push({...check(z,g.positive,g.negative),order:g.size,diameter:g.diameter});}}
 if(large){const [z,g]=large.map(p=>JSON.parse(fs.readFileSync(p,'utf8')));checks.push(check(z,g.translation_distances,g.rotated_translation_distances.map(x=>x+1)));}return checks;}
if(require.main===module)console.log(JSON.stringify(run(process.argv[2],process.argv.length===5?process.argv.slice(3):null)));module.exports={literalCircle,check,run};
