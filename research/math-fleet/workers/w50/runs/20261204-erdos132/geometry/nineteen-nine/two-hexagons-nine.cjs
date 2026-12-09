'use strict';
// Integer coefficients in Z[z], z^2=z-1, z=exp(i*pi/3).
const Z=[0n,0n],I=[1n,0n],H=[0n,1n];
const zero=a=>!a[0]&&!a[1], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], neg=a=>[-a[0],-a[1]];
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]];
const conj=a=>[a[0]+a[1],-a[1]];
function trim(p){while(p.length&&zero(p.at(-1)))p.pop();return p;}
function plus(a,b){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>add(a[i]||Z,b[i]||Z)));}
const scale=(a,k)=>trim(a.map(v=>mul(v,k))),sub=(a,b)=>plus(a,scale(b,[-1n,0n]));
function multiply(a,b){if(!a.length||!b.length)return [];const r=Array(a.length+b.length-1).fill(Z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=add(r[i+j],mul(a[i],b[j]));return trim(r);}
const mono=(n,c)=>[...Array(n).fill(Z),c];
const igcd=(a,b)=>b?igcd(b,a%b):a<0n?-a:a;
function primitive(p,strip=true){
 let r=trim(p.slice());if(!r.length)return [];
 if(strip)while(zero(r[0]))r.shift();
 const lead=conj(r.at(-1));r=r.map(x=>mul(x,lead));
 const g=r.flat().reduce(igcd,0n);return r.map(([a,b])=>[a/g,b/g]);
}
const key=p=>p.map(c=>c.join(',')).join(';');
function gcd(a,b){
 let f=primitive(a),g=primitive(b);
 while(g.length){while(f.length>=g.length){let k=f.length-g.length;
   f=primitive(sub(scale(f,g.at(-1)),[...Array(k).fill(Z),...scale(g,f.at(-1))]),false);
 }[f,g]=[g,f];}return primitive(f);
}
function quotient(a,b){
 let f=primitive(a),g=primitive(b),q=[];
 if(!g.length)throw Error('division by zero');
 while(f.length>=g.length){
  const k=f.length-g.length,u=f.at(-1),v=g.at(-1);
  q=plus(scale(q,v),mono(k,u));
  f=sub(scale(f,v),[...Array(k).fill(Z),...scale(g,u)]);
 }
 if(f.length)throw Error('inexact quotient');return primitive(q);
}
function squarefree(p){p=primitive(p);if(p.length<2)return p;return quotient(p,gcd(p,p.slice(1).map((c,i)=>mul(c,[BigInt(i+1),0n]))));}
const excluded=sub(mono(12,I),[I]);
const cleanCache=new Map();
function physical(p){
 const id=key(primitive(p));if(cleanCache.has(id))return cleanCache.get(id);
 let f=squarefree(p);if(f.length>1)f=quotient(f,gcd(f,excluded));
 if(f.length>1)f=gcd(f,f.slice().reverse().map(conj));
 cleanCache.set(id,f);return f;
}
const units=[I];for(let i=1;i<6;i++)units.push(mul(units.at(-1),H));
const unit=i=>units[(i%6+6)%6], scalar=i=>[BigInt(i),0n];
const labels=[1,3,4].map(v=>mono(2,scalar(v)));
for(let i=0;i<6;i++)labels.push(sub(sub(mono(2,scalar(2)),mono(3,unit(i))),mono(1,unit(-i))));
const exponent=(i,j)=>[mono(2+j,mul(scalar(3),unit(i))),mono(2-j,mul(scalar(3),unit(-i)))];
const pins=Array.from({length:12},(_,k)=>exponent(k%6,Number(k>=6)));
function sq(p,q){return multiply(sub(p[0],q[0]),sub(p[1],q[1]));}
const actual=labels.map(L=>multiply(mono(2,scalar(9)),L));
function pointFrom(word){
 const u=[[],[]];for(let i=0;i<3;i++)for(let j=0;j<2;j++)u[j]=sub(u[j],scale(labels[word[i]],unit((j===0?1:-1)*2*i)));return u;
}
function restrict(previous,polys){
 if(polys.some(f=>!f.length))return previous;
 if(previous===null){const out=new Map();for(const p of polys){const g=physical(p);if(g.length>1)out.set(key(g),g);}return [...out.values()];}
 const out=new Map();
 for(const h of previous)for(const p of polys){const f=gcd(h,p);if(f.length>1)out.set(key(f),f);}
 return [...out.values()];
}
function same(p,q){return !sub(p[0],q[0]).length&&!sub(p[1],q[1]).length;}
function project(required=[1,3,5,6,7,8,9,10]){
 const generic=[],finite=[],counts={pins:0,first:0,all:0};
 for(let a=0;a<9;a++)for(let b=0;b<9;b++)for(let c=0;c<9;c++){
  const word=[a,b,c],p=pointFrom(word);
  if(pins.some(q=>same(p,q))){counts.pins++;continue;}
  let req=restrict(null,[sub(sq(p,pins[0]),actual[a])]);
  if(req!==null&&!req.length)continue;counts.first++;
  for(const i of required){
   const s=sq(p,pins[i]);req=restrict(req,actual.map(z=>sub(s,z)));
   if(req!==null&&!req.length)break;
  }
  if(req===null)generic.push(word);
  else if(req.length){counts.all++;finite.push({word,factors:req.map(key)});}
 }
 return {generic,finite,counts};
}
module.exports={project,quotient,sub,mono,I};
if(require.main===module){
const r=project(), roots=[...new Set(r.finite.flatMap(v=>v.factors))];
for(const s of roots){const f=s.split(';').map(c=>c.split(',').map(BigInt));quotient(sub(mono(18,I),[I]),f);}
if(r.counts.pins!==12||r.counts.first!==565||r.finite.length!==6||r.generic.length!==1||r.generic[0].join(',')!=='0,0,0'||roots.length!==4)throw Error('unexpected two-hexagon census');
console.log(JSON.stringify(r,null,2));
}
