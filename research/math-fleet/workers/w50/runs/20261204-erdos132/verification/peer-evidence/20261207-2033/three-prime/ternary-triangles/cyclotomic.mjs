import {realSigns} from './real-signs.mjs';
export function stage(p,a,k=4){
 const m=4*p**a,arch=realSigns(m),gcd=(x,y)=>y?gcd(y,x%y):x,prime=n=>n>=2&&!Array.from({length:Math.floor(Math.sqrt(n))-1},(_,j)=>j+2).some(d=>n%d===0);
 let q=m+1;while(!prime(q))q+=m;
 const mod=x=>(x%m+m)%m,pow=(v,e)=>{let r=1;while(e){if(e%2)r=r*v%q;v=v*v%q;e=Math.floor(e/2);}return r;};
 const U=Array.from({length:m},(_,j)=>j).filter(j=>gcd(j,m)===1), smallPrimes=[...new Set(Array.from({length:m},(_,j)=>j+2).filter(z=>z<=m&&m%z===0&&prime(z)))];
 let z=2;while(pow(z,m)!==1||smallPrimes.some(s=>pow(z,m/s)===1))z++;
 const W=[1],log=new Map([[1,0]]);for(let i=1;i<m;i++){W[i]=W[i-1]*z%q;log.set(W[i],i);}
 const d=2*(p-1)*p**(a-1),step=2*p**(a-1);
 const basis=Array.from({length:m},(_,e)=>{let s=e%(m/2),sign=e>=m/2?-1:1;if(s<d)return [[s,sign]];return Array.from({length:p-1},(_,j)=>[s-d+j*step,((j%2)?1:-1)*sign]);});
 const poly=(v,ex=0,conj=1)=>{let row=new Map;for(const term of v){let s=term>=0?1:-1,e=term>=0?term:-term-1;for(const [j,c] of basis[mod(ex+conj*e)])row.set(j,(row.get(j)||0)+c*s);}
 return [...row].filter(x=>x[1]!==0).sort((a,b)=>a[0]-b[0]).map(x=>x.join(':')).join('/');};
 const vals=v=>U.map(s=>{let n=0;for(const t of v)n+=t>=0?W[mod(t*s)]:-W[mod((-t-1)*s)];return(n%q+q)%q;});

 const singleton=Array.from({length:m},(_,i)=>[i]),rayKeys=new Set(singleton.map(s=>poly(s)));const combined=(x,y,sign)=>[...x,...y.map(s=>sign===1?s:-s-1)];let records=0;
 const memo=new Map,cacheloc=new Map;
 function data(v){const normkey=poly(v);if(memo.has(normkey))return memo.get(normkey);
  const values=vals(v);let norm=1;for(let x of values)norm=norm*x%q;const n=values.length;
  const ratio=values[n-1]?(values[0]*pow(values[n-1],q-2)%q):null;
  const possibly=ratio==null?Array.from({length:m},(_,i)=>i):(log.has(ratio)?[log.get(ratio)]:[]);
  let inv=possibly.some(e=>poly(v,e,-1)===normkey), long=arch.longer(v);
  const forced=norm!==1||!inv, reject=inv&&(norm!==1||long);
  let sig=null;
  if(forced&&!inv&&norm!==0){let s0=ratio,R=[],u=0;for(let i=0;i<n;i++){const h=U[i];const lhs=values[i]*pow(values[n-1-i],q-2)%q;const val=lhs*pow(pow(s0,h),q-2)%q;R.push(val);if(i>=k)break;}sig=R.join(',');}
  const result={reject,nonunit:forced,sig,ray:!v.length?false:normkey!==''&&rayKeys.has(normkey)};
  if(normkey===''){result.zero=true;result.reject=false;}memo.set(normkey,result);records++;return result;
 }
 const pairs=new Map; function equivalent(v,w){const key=[poly(v),poly(w)].sort().join("|");if(pairs.has(key))return pairs.get(key);const C=[];for(const t of v)for(const h of w){const z=mod((t<0?-t-1:t)-(h<0?-h-1:h));C.push((t<0)===(h<0)?z:-z-1);}const orig=poly(C),vs=vals(C);let candidates=null;for(let i=0;i<U.length;i++){const den=vs[vs.length-1-i];if(!den)continue;const r=vs[i]*pow(den,q-2)%q;if(!log.has(r)){candidates=[];break;}let t=log.get(r);candidates=[...Array(m).keys()].filter(j=>j*U[i]%m===t);break;}const good=(candidates||[...Array(m).keys()]).some(e=>poly(C,e,-1)===orig);pairs.set(key,good);return good;} function acceptable(points,sig=null){let firstNonunit=null;for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){
 const r=data(combined(points[i],points[j],-1));if(r.zero||r.reject)return false;
 if(r.nonunit){const v=combined(points[i],points[j],-1);if(firstNonunit!==null&&!equivalent(firstNonunit,v))return false;firstNonunit??=v;} if(r.sig!==null){if(sig!==null&&sig!==r.sig)return false;sig=r.sig;}}return true;}
 return {m,q,U,z,data,poly,combined,singleton,acceptable,records:()=>records};
}