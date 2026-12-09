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

const units=[I];for(let i=1;i<6;i++)units.push(mul(units.at(-1),H));
const unit=i=>units[(i%6+6)%6],scalar=i=>[BigInt(i),0n],P=i=>[scalar(i)],s=mono(1,I),S2=mono(2,I);
const u=unit(2),A0=plus(P(1),plus(s,S2)),factor=sub([u],P(1));
const A=[A0,plus(A0,factor),plus(A0,multiply(factor,plus(P(1),s)))];
const bars=p=>Array.from({length:3},(_,i)=>conj(p[2-i]||Z));
const pins=Array.from({length:9},(_,i)=>{
 const e=2*Math.floor(i/3),a=A[i%3];
 return [scale(multiply(S2,a),unit(e)),scale(trim(bars(a)),unit(-e))];
});
const sq=(a,b)=>multiply(sub(a[0],b[0]),sub(a[1],b[1]));
const lengths=[...new Map(pins.flatMap((a,i)=>pins.slice(0,i).map(b=>{const l=sq(a,b);return[key(l),l]}))).values()];
if(lengths.length!==7)throw Error('expected seven generic squared distances: '+lengths.length);
const norm=p=>multiply(p[0],p[1]),N=norm(pins[0]),bad=[N,...lengths];
for(let i=0;i<7;i++)for(let j=0;j<i;j++)bad.push(sub(lengths[i],lengths[j]));
const cache=new Map();function physical(p){
 let f=squarefree(p);if(f.length<=1)return f;
 const tag=key(f);if(cache.has(tag))return cache.get(tag);
 f=gcd(f,f.slice().reverse().map(conj));
 for(const b of bad){if(f.length<=1)break;f=quotient(f,gcd(f,b));}
 cache.set(tag,f);return f;
}
function restrict(previous,polys){
 if(polys.some(f=>!f.length))return previous;
 if(previous===null){const out=new Map();for(const p of polys){const g=physical(p);if(g.length>1)out.set(key(g),g);}return [...out.values()];}
 const out=new Map();for(const h of previous)for(const p of polys){const f=gcd(h,p);if(f.length>1)out.set(key(f),f);}
 return [...out.values()];
}
function cycleExtensions(){
 const generic=[],finite=[];let tests=0;
 for(let a=0;a<7;a++)for(let b=0;b<7;b++)for(let c=0;c<7;c++){
    tests++;const word=[a,b,c],L=word.map(i=>lengths[i]);
    const F=sign=>L.reduce((base,l,j)=>sub(base,scale(l,unit(sign*2*j))),[]);
    const B=F(1),C=F(-1),T=sub(L.reduce(plus,[]),scale(N,scalar(3)));
    let req=restrict(null,[sub(multiply(B,C),scale(multiply(T,N),scalar(3)))]);
    const offset=multiply(T,N);
    for(const i of [1,2,4,5,7,8]){
      if(req!==null&&!req.length)break;
      const p=pins[i],rhs=sub(sub(plus(offset,scale(multiply(N,norm(p)),scalar(3))),multiply(B,multiply(pins[0][0],p[1]))),multiply(C,multiply(pins[0][1],p[0])));
      req=restrict(req,lengths.map(l=>sub(rhs,scale(multiply(N,l),scalar(3)))));
    }
    if(req===null)generic.push(word);else if(req.length)finite.push({word,factors:req.map(key)});
 }
 return {tests,generic,finite};
}
module.exports={cycleExtensions};
if(require.main===module)console.log(JSON.stringify(cycleExtensions()));
