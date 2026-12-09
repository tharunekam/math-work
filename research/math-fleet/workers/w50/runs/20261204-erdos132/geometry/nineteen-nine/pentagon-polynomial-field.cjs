'use strict';
const Z=[0n,0n],q=(a,b=0)=>[BigInt(a),BigInt(b)],add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[0],-a[1]],mul=(a,b)=>[a[0]*b[0]+a[1]*b[1],a[0]*b[1]+a[1]*b[0]+a[1]*b[1]],con=a=>[a[0]+a[1],-a[1]],nz=a=>!!(a[0]||a[1]),integer=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){const d=a%b;a=b;b=d;}return a;};
const trim=p=>{while(p.length&&!nz(p.at(-1)))p.pop();return p;},plus=(p,r)=>trim(Array.from({length:Math.max(p.length,r.length)},(_,i)=>add(p[i]||Z,r[i]||Z))),minus=(p,r)=>plus(p,r.map(neg)),sc=(p,v)=>trim(p.map(x=>mul(x,v))),times=(p,r)=>{if(!p.length||!r.length)return [];const a=Array.from({length:p.length+r.length-1},()=>Z);for(let i=0;i<p.length;i++)for(let j=0;j<r.length;j++)a[i+j]=add(a[i+j],mul(p[i],r[j]));return trim(a);};
function prime(p){if(!p.length)return [];const t=sc(p,con(p.at(-1))),g=t.flat().reduce(integer,0n);return t.map(v=>[v[0]/g,v[1]/g]);}
function rem(a,b){let f=a;while(f.length>=b.length){const j=f.length-b.length;f=prime(minus(sc(f,b.at(-1)),[...Array(j).fill(Z),...sc(b,f.at(-1))]));}return f;}
function gcd(a,b){let x=prime(a),y=prime(b);while(y.length){const z=rem(x,y);x=y;y=z;}return x;}
function quotient(a,b){if(!b.length)throw Error('division');let f=a,r=[];while(f.length>=b.length){const h=f.length-b.length,v=f.at(-1),c=b.at(-1);r=plus(sc(r,c),[...Array(h).fill(Z),v]);f=minus(sc(f,c),[...Array(h).fill(Z),...sc(b,v)]);}if(f.length)throw Error('nonzero remainder');return prime(r);}
function key(p){return prime(p).map(v=>v.join(',')).join('|');}

module.exports={Z,q,add,neg,mul,con,nz,integer,trim,plus,minus,sc,times,prime,rem,gcd,quotient,key};