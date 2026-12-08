"use strict";
// Punctured square pairs at the two conjugate top atoms of six-cutoff chart 9.
// All squared distances are compared in an exact real multiquadratic power basis.
const pins=[[5,0],[0,5],[-5,0],[4,3],[-3,4],[-4,-3]],gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),bgcd=(a,b)=>b?bgcd(b,a%b):a<0n?-a:a;
const H=[...new Set(pins.flatMap(([x,y],i)=>pins.slice(0,i).map(([a,b])=>(x-a)**2+(y-b)**2)))];
const rows=[],put=(x,y,b=0,e=0,d=1,n=1)=>{if(!n)return;if(n<0){x=-x;y=-y;b=-b;e=-e;n=-n;}if(d===1){x+=b;y+=e;b=e=0;}rows.push({x,y,b,e,d,n});};
for(const p of pins)put(...p);put(0,0);
for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let c=b+1;c<6;c++){
 const [u,v]=pins[a],[x,y]=pins[b],[s,t]=pins[c],A=2*(x-u),B=2*(y-v),C=2*(s-u),D=2*(t-v),den=A*D-B*C;
 for(const i of H)for(const j of H)for(const k of H){const p=i-j,q=i-k,nx=p*D-B*q,ny=A*q-p*C;
  if((nx-den*u)**2+(ny-den*v)**2===i*den*den)put(nx,ny,0,0,1,den);}
}
const axes=new Map();for(let i=0;i<6;i++)for(let j=0;j<i;j++){let x=pins[i][1]-pins[j][1],y=pins[j][0]-pins[i][0],g=gcd(x,y);if(x<0||x===0&&y<0)g=-g;x/=g;y/=g;axes.set([x,y].join(),[x,y]);}
for(const [x,y] of axes.values())for(const [a,b] of pins)for(const h of H){const v=x*x+y*y,s=x*a+y*b;let D=s*s-v*(25-h);if(D<0)continue;
 let k=1;for(let p=2;p*p<=D;p++)while(D%(p*p)===0){D/=p*p;k*=p;}if(!D){D=1;k=0;}for(const sign of [-1,1])put(x*s,y*s,sign*x*k,sign*y*k,D,v);}
const L=rows.reduce((l,p)=>l/bgcd(l,BigInt(p.n))*BigInt(p.n),1n);
const insert=(m,d,v)=>{const z=(m.get(d)||0n)+v;if(z)m.set(d,z);else m.delete(d);},mk=(a,b,d)=>{const q=new Map();insert(q,1,a);insert(q,d,b);return q;};
const key=q=>[...q].sort((a,b)=>a[0]-b[0]).map(([d,v])=>d+'='+v).join(','),sub=(a,b)=>{const q=new Map(a);for(const [d,v] of b)insert(q,d,-v);return q;};
function squared(p,q){const z=new Map();for(let i=0;i<2;i++){const X=sub(p[i],q[i]);for(const [a,b] of X)for(const [c,d] of X){const g=gcd(a,c);insert(z,a/g*(c/g),BigInt(g)*b*d);}}return key(z);}
const P=[],seen=new Set();for(const q of rows){const f=L/BigInt(q.n),a=[mk(BigInt(q.x)*f,BigInt(q.b)*f,q.d),mk(BigInt(q.y)*f,BigInt(q.e)*f,q.d)],k=a.map(key).join('/');if(!seen.has(k)){P.push(a);seen.add(k);}}
const labels=new Map(),ids=new Set();const label=(p,q)=>{const k=squared(p,q);if(!labels.has(k))labels.set(k,labels.size);return labels.get(k);};
for(let i=0;i<6;i++)for(let j=0;j<i;j++)ids.add(label(P[i],P[j]));if(ids.size!==6)throw Error('old palette');
const banks=[],pts=[];for(let i=6;i<P.length;i++){const s=new Set(ids);for(let j=0;j<6;j++)s.add(label(P[i],P[j]));if(s.size<=8){pts.push(P[i]);banks.push([...s]);}}
const edge=pts.map((p,i)=>pts.slice(0,i).map(q=>label(p,q)));let visits=0,maximum=0;const histogram={};function go(chosen,start,s){visits++;maximum=Math.max(maximum,6+chosen.length);histogram[6+chosen.length]=(histogram[6+chosen.length]||0)+1;
 for(let i=start;i<pts.length;i++){const v=new Set([...s,...banks[i],...chosen.map(j=>edge[i][j])]);if(v.size<=8){chosen.push(i);go(chosen,i+1,v);chosen.pop();}}}go([],0,ids);
console.log(JSON.stringify({old:H.sort((a,b)=>a-b),axes:axes.size,rawCandidates:rows.length,distinct:P.length,compatibleExtra:pts.length,visits,maximum,histogram},null,2));