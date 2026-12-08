const trim=a=>{if(a.some(x=>!Number.isSafeInteger(x)))throw Error('unsafe coefficient');a=a.slice();while(a.length&&a[a.length-1]===0)a.pop();return a};
const add=(p,q,k=1)=>trim(Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0)+k*(q[i]||0)));
const mul=(a,b)=>{let c=[];for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++){const v=a[i]*b[j];if(!Number.isSafeInteger(v))throw Error("unsafe product");c[i+j]=(c[i+j]||0)+v;if(!Number.isSafeInteger(c[i+j]))throw Error("unsafe partial sum")};return trim(c)};
const scale=(p,n)=>trim(p.map(x=>n*x));
function gcdInt(a,b){while(b)[a,b]=[b,a%b];return Math.abs(a)}
function prim(p){p=trim(p);if(!p.length)return [];let g=p.reduce(gcdInt,0)*Math.sign(p[p.length-1]);return p.map(x=>x/g)}
function profiles(r,s,t){
 const g=r+s-t,den=4*r*s-g*g,P=[],lev=[[],[1],[0,1]];
 for(let i=0;i<3;i++)for(let j=0;j<3;j++)for(let k=0;k<3;k++){
  const h=lev[i],u=add(h,lev[j],-1),v=add(h,lev[k],-1);
  const L=add(add(scale(u,2*r*s-g*s),scale(v,2*r*s-g*r)),scale(h,-den));
  const Q=add(add(scale(mul(u,u),s),scale(mul(u,v),-g)),scale(mul(v,v),r));
  P.push({idx:9*i+3*j+k,i,j,k,L,Q,u,v,r,s,g,den});
 }return P;
}
function values(P){const n=P.length,r=P[0].r,s=P[0].s,g=P[0].g,den=P[0].den,N0=r*s*(r+s-g);
 function E(i,j){const u=add(P[i].u,P[j].u,-1),v=add(P[i].v,P[j].v,-1);return add(add(scale(mul(u,u),s),scale(mul(u,v),-g)),scale(mul(v,v),r))}
 const ep=P.map((_,i)=>P.map((_,j)=>E(i,j)));
 function bank(i,j,a){const e=ep[i][j],w=a*den;const hit=P.map(z=>{const l=add(P[i].L,z.L,-1),q=add(P[i].Q,z.Q,-1);return add(mul(e,mul(l,l)),scale(mul(q,q),-w))});
  function label(k,l){const ekl=ep[k][l],pre=add(scale(add(ekl,P[i].Q,-1),w),scale(e,-N0));
   return [1,3].map(h=>add(scale(ekl,a),scale(e,-h))).concat([[],[1],[0,1]].map(h=>{const q=add(P[i].L,scale(h,den));return add(mul(pre,pre),scale(mul(e,mul(q,q)),-w))}));
  }return {hit,label,e,w}
 }
 return {bank};
}
function shifted(P){let a=[];for(let k=P.length-1;k>=0;k--)a=add(mul(a,[1,1]),[P[k]]);return a}
function excludePos(P){const a=shifted(P);return a.length>0&&(a.every(x=>x>=0)||a.every(x=>x<=0))}
const absI=x=>x<0n?-x:x;
function gcdI(a,b){a=absI(a);b=absI(b);while(b)[a,b]=[b,a%b];return a}
function F(x,y=0n,z=1n){if(Array.isArray(x))return x;x=BigInt(x);y=BigInt(y);z=BigInt(z);if(!z)throw Error('zero denominator');let d=gcdI(gcdI(x,y),z)*(z<0n?-1n:1n);return [x/d,y/d,z/d]}
function A(x,y){x=F(x);y=F(y);return F(x[0]*y[2]+x[2]*y[0],x[1]*y[2]+x[2]*y[1],x[2]*y[2])}
function N(x){x=F(x);return F(-x[0],-x[1],x[2])}
function S(x,y){return A(x,N(y))}
function M(x,y){x=F(x);y=F(y);return F(x[0]*y[0]+3n*x[1]*y[1],x[0]*y[1]+x[1]*y[0],x[2]*y[2])}
function sg(x){x=F(x);const [a,b]=x;const s=z=>z===0n?0:z>0n?1:-1;if(!a)return s(b);if(!b||s(a)===s(b))return s(a);return s(a)*s(a*a-3n*b*b)}
function poly(p,x){return p.reduceRight((v,c)=>A(M(v,x),c),F(0))}
function triangle(pool,edge) {
  for(let i=0;i<pool.length;i++) for(let j=0;j<i;j++) {
    if(!edge(pool[i],pool[j])) continue;
    for(let k=0;k<j;k++) if(edge(pool[i],pool[k]) && edge(pool[j],pool[k])) return true;
  }
  return false;
}

export {profiles,values,prim,excludePos,mul,triangle,F,A,N,S,M,sg,poly};
