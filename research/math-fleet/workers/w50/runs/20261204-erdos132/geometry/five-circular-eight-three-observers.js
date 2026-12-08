'use strict';
function rankThreeObservers(){
 const mon=(a,b,c,k=1)=>new Map([[65536*a+256*b+c,k]]),unpack=i=>{const a=Math.round(i/65536),b=Math.round((i-65536*a)/256);return [a,b,i-65536*a-256*b];},add=(p,q,s=1)=>{const z=new Map(p);for(const [i,v] of q){const c=(z.get(i)||0)+s*v;if(c)z.set(i,c);else z.delete(i);}return z;},sub=(p,q)=>add(p,q,-1),mul=(p,q)=>{const s=new Map();for(const [i,a] of p)for(const [j,b] of q){const k=i+j,v=(s.get(k)||0)+a*b;if(v)s.set(k,v);else s.delete(k);}return s;},sq=p=>mul(p,p),sc=(p,n)=>new Map([...p].map(([k,v])=>[k,n*v])),unit=mon(0,0,0),val=k=>mon(0,0,0,k);
 const tr=(a,b,c)=>add(mon(a,b,c),mon(-a,-b,-c)),sin=(a,b,c)=>sub(mon(a,b,c),mon(-a,-b,-c)),A=sin(1,0,0),B=sin(0,1,0),E=sin(0,0,1),C=tr(1,0,0),D=tr(0,1,0),F=tr(0,0,1),L=sub(D,C),AL=mul(A,L),CFA=mul(sub(C,F),A),EL=mul(E,L),A2=sq(A),L2=sq(L),AL2=sq(AL),CLA2=mul(mul(C,L),A2);
 const labels=[[2,0,0],[0,2,0],[1,1,0],[1,-1,0],[-1,0,1],[1,0,1],[0,-1,1],[0,1,1]],H=labels.map(v=>sub(val(2),tr(...v))),pairs=[];for(let i=0;i<8;i++)for(let j=0;j<8;j++)if(i!==j)pairs.push({i,j,delta:sub(H[i],H[j]),sum:add(H[i],H[j])});
 const records=[];for(const a of pairs)if(a.i<a.j)for(const b of pairs)records.push([a.i,a.j,b.i,b.j]);
 function build(w){const p=pairs.find(t=>t.i===w[0]&&t.j===w[1]),q=pairs.find(t=>t.i===w[2]&&t.j===w[3]),u=sub(p.sum,q.sum),delta=p.delta;return {r1:sub(mul(A,q.delta),mul(B,delta)),r2:add(add(sub(mul(sub(sc(p.sum,2),val(4)),AL2),mul(sq(u),A2)),mul(sq(delta),L2)),sc(mul(u,CLA2),2)),extra:H.flatMap(h=>[1,-1].map(sign=>add(sub(mul(sub(sc(h,2),p.sum),AL),mul(u,CFA)),mul(delta,EL),sign))),off:add(mul(sub(p.sum,val(4)),L),mul(C,u))};}
 return {labels,H,pairs,records,build,unpack,mon,add,sub,mul,unit};}
module.exports={rankThreeObservers};
