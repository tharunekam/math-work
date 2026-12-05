"use strict";

// Exact symbolic replay for the two-variable slices, cyclic chambers, and
// six distinct-colour squares. Coefficients are small exact integers.
function clean(m) { for (const [k,v] of m) if (!v) m.delete(k); return m; }
function atom(i) {return new Map([[String(i),1]]);}
function cn(n){return clean(new Map([["",n]]));}
function add(...xs){const m=new Map();for(const p of xs)for(const [k,v] of p)m.set(k,(m.get(k)||0)+v);return clean(m);}
function mul(...xs){let m=cn(1);for(const p of xs){const d=new Map();for(const [i,v] of m)for(const [j,w] of p){const k=[...(i+j)].sort().join("");d.set(k,(d.get(k)||0)+v*w);}m=clean(d);}return m;}
const neg=p=>mul(cn(-1),p),sub=(a,b)=>add(a,neg(b)),cube=x=>mul(x,x,x);
const scale=(n,p)=>mul(cn(n),p),sum=ws=>add(...ws);
function checkEq(l,r,label){let v=sub(l,r);if(v.size)throw Error(label+JSON.stringify([...v]));}
function nonnegative(p,label){if([...p.values()].some(v=>v<0))throw Error(label);}
const words="002 003 013 024 025 034 035 113 115 122 123 124 125 134 144 145 255 345".split(" ");
const P=(...w)=>sum(words.map(t=>scale(new Set(t).size===3?6:3,mul(...[...t].map(i=>w[+i])))));
const T=(x,y,z)=>add(scale(6,mul(x,y,z)),scale(3,add(mul(x,x,y),mul(y,y,z),mul(z,z,x))));
const v=Array.from({length:6},(_,i)=>atom(i)),[a,b,c,d,e,f]=v,Z=cn(0),t=add(a,b);
const L=P(t,Z,c,d,e,f),R=P(Z,t,c,d,e,f),skew=add(c,f);
checkEq(sub(add(mul(a,L),mul(b,R)),mul(t,P(...v))),scale(3,mul(a,b,t,skew)),"strict chord");
const Lgap=sub(T(add(t,e,f),add(c,d),Z),L),Rgap=sub(T(t,add(d,f),add(c,e)),R);
nonnegative(Lgap,"left homomorphism");nonnegative(Rgap,"right homomorphism");
const x=a,y=b,z=c,top=add(x,y,z),mid=add(y,z),s=add(top,mid,z);
const chambers=[sub(scale(5,cube(s)),scale(9,T(top,mid,z))),sub(scale(5,cube(s)),scale(9,T(mid,top,z)))];
chambers.forEach((p,i)=>nonnegative(p,"cyclic chamber "+i));
const distinct=[],squares=[];
for(let i=0;i<6;i++)for(let j=i+1;j<6;j++){for(let k=j+1;k<6;k++)distinct.push(mul(v[i],v[j],v[k]));
  const diff=sub(v[i],v[j]),both=add(v[i],v[j]),others=sum(v.filter((_,k)=>k!==i&&k!==j));
  squares.push(mul(diff,diff,add(scale(4,both),scale(16,others))));}
checkEq(sub(scale(20,cube(sum(v))),scale(216,sum(distinct))),sum(squares),"six squared differences");
function record(p){return Object.fromEntries([...p].sort());}
console.log(JSON.stringify({strict_chord:"equal",left_error:record(Lgap),right_error:record(Rgap),
  cyclic_chambers:chambers.map(record),six_squares:"equal",integer_arithmetic:true},null,2));
