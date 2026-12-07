// Angles are turns modulo one. A constant c denotes c / denominator.
export const denominator = 6 ** 8;
export function smoothZero(terms, dimension, receive, options={}) {
 const D=options.denominator||denominator, slots=options.slots||6, nodesByDivisor=new Set();
 const mod=(x,n)=>(x%n+n)%n, dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0);
 const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>Number(i===j)));
 const plus=(u,v)=>u.map((x,i)=>x+v[i]), scale=(n,u)=>u.map(x=>n*x);
 function bez(a,b){if(!b)return [Math.abs(a),Math.sign(a),0];const [g,s,t]=bez(b,a%b);return [g,t,s-Math.trunc(a/b)*t];}
 function impose(row,b){
  const r=row.slice(), columns=id(r.length);
  for(let j=1;j<r.length;j++){
   if(!r[j])continue;
   const a=r[0],t=r[j],[g,s,u]=bez(a,t),v=columns[0],w=columns[j];
   columns[0]=plus(scale(s,v),scale(u,w)); columns[j]=plus(scale(-t/g,v),scale(a/g,w)); r[0]=g;r[j]=0;
  }
  if(r[0]<0){columns[0]=scale(-1,columns[0]);r[0]*=-1;}
  const g=r[0],h=bez(g,D)[0],k=mod(b,D);nodesByDivisor.add(g);
  if(k%h)throw Error('constant denominator would be insufficient');
  const [one,inverse]=bez(g/h,D/h);if(one!==1)throw Error('non-coprime quotient');
  const root=mod(k/h*inverse,D/h);
  return Array.from({length:h},(_,j)=>({base:scale(root+j*(D/h),columns[0]).map(x=>mod(x,D)),columns:columns.slice(1)}));
 }
 let nodes=0,total=0;
 function descend(original,expression){
  nodes++;
  const groups=new Map();
  for(const t of expression){
   const key=t.v.join(',')+'|'+t.c%(D/slots);let g=groups.get(key);
   if(!g){g={t,coeff:Array(slots).fill(0)};groups.set(key,g);}
   g.coeff[Math.floor(t.c/(D/slots))]++;
  }
  const nonzero=({coeff:c})=>{
   if(slots===2)return c[0]!==c[1];
   const p=slots/2,first=c[0]-c[p];
   for(let j=1;j<p;j++)if(c[j]-c[j+p]!==((j%2)?-first:first))return true;
   return false;
  };
  const witness=[...groups.values()].find(nonzero);
  if(!witness){total++;receive(original);return;}
  const seen=new Set(),t=witness.t;
  for(const u of expression){
   const raw=t.v.map((v,i)=>v-u.v[i]);if(!raw.some(Boolean))continue;
   for(let j=0;j<slots;j++){
    let c=mod(u.c-t.c+j*(D/slots),D),row=raw;
    if(raw.find(Boolean)<0){row=scale(-1,raw);c=mod(-c,D);}
    const key=row.join(',')+':'+c;if(seen.has(key))continue;seen.add(key);
    for(const {base,columns} of impose(row,c)){
     const subst=v=>({c:mod(v.c+dot(v.v,base),D),v:columns.map(w=>dot(v.v,w))});
     descend(original.map(subst),expression.map(subst));
    }
   }
  }
 }
 descend(id(dimension).map(v=>({c:0,v})),terms);
 return {D,nodes,total,divisors:[...nodesByDivisor].sort((a,b)=>a-b)};
}
