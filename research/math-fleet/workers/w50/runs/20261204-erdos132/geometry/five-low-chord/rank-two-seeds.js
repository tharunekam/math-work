'use strict';
function lowChordExactHost(order,gap) {
 const d=order===6?1:3,C=x=>Array.from({length:d},(_,i)=>i?0n:BigInt(x)),u=d===1?C(1):[0n,1n,0n];
 const add=(a,b)=>a.map((z,i)=>z+b[i]),sub=(a,b)=>a.map((z,i)=>z-b[i]),mul=d===1?((a,b)=>[a[0]*b[0]]):((a,b)=>{
  const [x,y,z]=a,[s,t,v]=b,h=y*v+z*t,j=z*v;
  return [x*s+h-j,x*t+y*s+2n*h-j,x*v+y*t+z*s-h+3n*j];
 });
 const zero=a=>a.every(x=>x===0n),O=C(0),I=C(1),k=sub(C(4),mul(u,u));
 const X=[C(2),u],Y=[O,I];for(let i=2;i<order;i++){X.push(sub(mul(u,X[i-1]),X[i-2]));Y.push(sub(mul(u,Y[i-1]),Y[i-2]));}
 const pins=X.map((x,i)=>[x,Y[i]]).filter((_,i)=>i!==0&&(order===6||i!==gap)),labels=[1,2,3].map(j=>[sub(C(8),mul(C(4),X[j])),O,O,O]).concat(pins.map(([x,y])=>[C(4),mul(C(-2),x),mul(C(-2),mul(k,y)),I]));
 const minus=(p,q)=>p.map((x,i)=>sub(x,q[i])),det=(a,b)=>sub(mul(a[0],b[1]),mul(a[1],b[0]));
 const e=minus(pins[1],pins[0]),f=minus(pins[2],pins[0]),frame=det(e,f),H=mul(C(2),mul(k,frame));
 const rows=pins.slice(3).map(p=>{const v=minus(p,pins[0]),b=det(v,f),c=det(e,v);return [sub(add(b,c),frame),sub(O,b),sub(O,c),frame];});
 const tables=rows.map(row=>Array.from({length:4096},(_,i)=>{const w=[i>>9,(i>>6)&7,(i>>3)&7,i&7];return [0,1,2,3].map(j=>row.reduce((s,c,i)=>add(s,mul(c,labels[w[i]][j])),O));}));
 return {d,C,O,I,k,add,sub,mul,zero,pins,labels,e,f,H,tables};
}
function rankTwoSeed(K,A,B,w) {
 const {O,I,zero,add,sub,mul,k,pins,labels,e,f,H}=K,cross=(i,j)=>sub(mul(A[i],B[j]),mul(A[j],B[i]));
 let ij;for(const p of [[1,2,3],[1,3,2],[2,3,1]])if(!zero(cross(p[0],p[1]))){ij=p;break;}
 if(!ij)return {type:[1,2,3].some(v=>!zero(cross(0,v)))?'inconsistent':'lowerRank'};
 const [i,j,v]=ij,D=cross(i,j),q=[];q[0]=[D,O];q[v]=[O,D];q[i]=[cross(j,0),cross(j,v)];q[j]=[cross(0,i),cross(v,i)];
 const scale=(a,c)=>a.map(z=>mul(z,c)),plus=(a,b)=>a.map((z,n)=>add(z,b[n])),minus=(a,b)=>a.map((z,n)=>sub(z,b[n]));
 const square=a=>[mul(a[0],a[0]),mul(K.C(2),mul(a[0],a[1])),mul(a[1],a[1])], norm=(a,b)=>plus(square(a),scale(square(b),k));
 const U=minus(norm(q[1],q[2]),[mul(q[3][0],D),mul(q[3][1],D),O]);
 const L=labels.map(a=>q.reduce((s,z,h)=>plus(s,scale(z,a[h])),[O,O]));
 const [h0,h1,h2]=[w>>12,(w>>9)&7,(w>>6)&7],a=minus(L[h0],L[h1]),b=minus(L[h0],L[h2]),hd=mul(H,D);
 const W=[scale(minus(scale(a,f[1]),scale(b,e[1])),k),minus(scale(b,e[0]),scale(a,f[0]))];
 const dx=W.map((z,l)=>minus(z,[mul(hd,pins[0][l]),O]));
 const V=minus(norm(...dx),[...scale(L[h0],mul(hd,H)),O]);
 const trim=p=>{let n=p.length;while(n&&zero(p[n-1]))n--;return p.slice(0,n);};
 const hasRoot=(p,h)=>zero(add(sub(mul(p[0],mul(h[1],h[1])),mul(p[1]||O,mul(h[0],h[1]))),mul(p[2]||O,mul(h[0],h[0]))));
 let g=trim(U),s=trim(V);if(g.length<2)throw Error('real paraboloid line failed');
 if(s.length===3&&g.length===3)s=trim(minus(scale(s,g[2]),scale(g,s[2])));
 if(s.length===3&&g.length===2){if(!hasRoot(s,g))return {type:'disjoint'};}
 else if(s.length===1)return {type:'disjoint'};
 else if(s.length===2){if(!hasRoot(g,s))return {type:'disjoint'};g=s;}
 const collisions=L.concat(L.flatMap((a,i)=>L.slice(0,i).map(b=>minus(a,b))));
 for(const h of collisions){if(zero(h[1])){if(zero(h[0]))return {type:'collision'};continue;}
  while(hasRoot(g,h)){if(g.length===2)return {type:'collision'};g=[sub(mul(g[1],h[1]),mul(g[2],h[0])),mul(g[2],h[1])];}
 }
 return {type:'finite',q,D,g};
}
module.exports={lowChordExactHost,rankTwoSeed};