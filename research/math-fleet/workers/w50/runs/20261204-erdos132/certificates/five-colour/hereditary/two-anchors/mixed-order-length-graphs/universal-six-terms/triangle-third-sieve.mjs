import {factor,split} from './orbit-sieve.mjs';
import {systems,bounds} from './triangle-third-orders.mjs';
const mod=(x,n)=>(x%n+n)%n,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const hs=[1,29,31,37,41];
export function third(mode,first,last){
 const eq=systems()[mode],ord=bounds(eq,mode==='np').orders,rows=[],physical=[];
 for(const n of ord.slice(first,last)){
  const fs=[split(n,0),split(n,1)],mixed=Array.from({length:n},(_,t)=>factor(n/gcd(t,n)).length>=2),units=Array.from({length:n},(_,i)=>i).filter(i=>gcd(i,n)===1);
  if(hs.some(h=>gcd(h,n)!==1))throw Error('nonunit automorphism');
  let targets=0,survive=0,triad=0;const seen=new Set;
  for(let a=1;a<n;a++)if(n%a===0&&mixed[a]&&30%(n/a)!==0){
   for(const side of [1,-1]){const s=side*n/6;if(!mixed[mod(a-s,n)]||30%(n/gcd(a-s,n))===0&&mod(30*a,n)===0)continue;
    for(let r=0;r<n;r++){if(mode!=='np'&&r!==3*a%n)continue;if(gcd(gcd(gcd(a,r),n/6),n)!==1||!mixed[mod(r-2*a,n)])continue;
     targets++;
     function sample(F,h){const {W,ell}=F,v=x=>W[mod(x*h,n)],Y=v(a)-v(2*a),W0=mod(Y-v(s),ell),Z=mod(Y+v(r),ell);return [Z,mod(Z-1,ell),mod(Z-v(s),ell),W0];}
     function tors(F,idx,relative){const {ell,pow}=F;let lhs,rhs;for(const h of hs){const B=sample(F,h),C=sample(F,-h),u=B[idx]*(relative?C[3]:1)%ell,v=C[idx]*(relative?B[3]:1)%ell;
       if(h===1){lhs=u;rhs=v;if(pow(u,n)!==pow(v,n))return false;}else if(u*pow(rhs,h)%ell!==v*pow(lhs,h)%ell)return false;}return true;}
     const j0=mode==='np'?0:2,rel=mode!=='mirrorPure';
     if(!fs.every(F=>tors(F,j0,rel)))continue;survive++;
     if(![0,1,2].every(j=>fs.every(F=>tors(F,j,false))||fs.every(F=>tors(F,j,true))))continue;triad++;
     for(const k of units){if(mod(side*k,6)!==1)continue;const A=mod(a*k,n),R=mod(r*k,n),u=mod(R-2*A,n),delta=Math.min(u,n-u);
      if(6*A>=n||A===0||6*delta>=n||delta===0)continue;const token=A+','+R;if(!seen.has(token)){seen.add(token);physical.push([n,A,R]);}}
    }
   }
  }rows.push({n,targets,survive,triad,physical:seen.size});
 }return {rows,physical};
}
