'use strict';
const idx=Array.from({length:256},(_,m)=>Array.from({length:8},(_,i)=>i).filter(i=>m&(1<<i))),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function reduce(s,rows,flat,visit,st){const small=n=>n>=-10000n&&n<=10000n;if(![s.D,...s.L.flat(),...s.T,...s.C,...rows.flatMap(r=>r.v)].every(small))return false;
 const L=s.L.map(v=>v.map(Number)),T=s.T.map(Number),B=s.C.map(Number),base=Number(s.D),counter=new Map(),initial=new Uint8Array(16);
 function put(bs,t){for(const [r,h,i]of t)bs[2*r+h]|=1<<i;}put(initial,flat);const qs=rows.map(v=>v.v.map(Number));
 for(let i=0;i<qs.length;i++){const [a,b,c]=qs[i];for(let j=0;j<i;j++){const [d,e,f]=qs[j];let h=b*f-c*e;if(!h)continue;let x=c*d-a*f,y=a*e-b*d;const n=gcd(gcd(x,y),h)*(h<0?-1:1);x/=n;y/=n;h/=n;
 const k=[h,x,y].join();let hit=counter.get(k);if(hit===false)continue;if(hit===undefined){const at=q=>q[0]*h+q[1]*x+q[2]*y,t=at(T),b=at(B),D=base*h;let valid=t>0&&(s.mixed?b>=0:t<=D);
 if(valid)valid=Number.isSafeInteger(b*b)&&Number.isSafeInteger(t*D)?t*D>b*b:BigInt(t)*BigInt(D)>BigInt(b)*BigInt(b);
 const v=valid?L.map(at):[];if(!valid||v.some(k=>k<=0)||new Set(v).size!==8){counter.set(k,false);continue;}st.positive++;hit={D,t,b,v,mask:initial.slice(),h,x,y};counter.set(k,hit);}put(hit.mask,rows[i].t);put(hit.mask,rows[j].t);}}
 st.vertices+=counter.size;for(const a of counter.values()){if(!a)continue;const {D,t,b,v,mask}=a;let upper=0;for(let r=0;r<8;r++)upper+=Math.min(s.cap[r],idx[mask[2*r]].length*idx[mask[2*r+1]].length);if(upper<12)continue;
 st.feasible[0]++;let compatible=0;const ws=[],d=D%101,T=t%101,B=b%101,vv=v.map(k=>k%101),det=d*T-B*B;for(let r=0;r<8;r++){let count=0;for(const i of idx[mask[2*r]])for(const j of idx[mask[2*r+1]]){const X=vv[r]+d-vv[i],Y=vv[r]+T-vv[j];if((d*T*X*X+d*d*Y*Y-2*d*B*X*Y-4*d*vv[r]*det)%101===0){count++;ws.push([r,i,j]);}}compatible+=Math.min(s.cap[r],count);}
 if(compatible<12)continue;const z={...s,D:BigInt(D),T:[BigInt(t)],C:[BigInt(b)],L:v.map(q=>[BigInt(q)]),dim:0};visit(z,ws,[a.h,a.x,a.y].map(String));}return true;}
module.exports={reduce};
