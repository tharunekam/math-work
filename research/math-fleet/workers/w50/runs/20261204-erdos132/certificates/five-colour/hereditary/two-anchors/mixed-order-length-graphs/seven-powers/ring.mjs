// Signed monomials use e for z^e and -e-1 for -z^e.
export function ring(p,a){
 const m=4*p**a, extent=2*p**(a-1), degree=(p-1)*extent;
 const mod=e=>(e%m+m)%m, gcd=(a,b)=>b?gcd(b,a%b):a;
 function prime(n){for(let i=2;i*i<=n;i++)if(n%i===0)return false;return n>=2;}
 let q=m+1;while(!prime(q))q+=m;
 if(q*q>Number.MAX_SAFE_INTEGER)throw Error('unsafe modular multiplication');
 const pow=(a,e)=>{let b=1;while(e){if(e%2)b=b*a%q;a=a*a%q;e=Math.floor(e/2);}return b;};
 let z=2;while(pow(z,m)!==1||pow(z,m/2)===1||pow(z,m/p)===1)z++;
 const W=[1],log=new Map([[1,0]]);
 for(let j=1;j<m;j++){W[j]=W[j-1]*z%q;log.set(W[j],j);}
 const U=Array.from({length:m},(_,j)=>j).filter(j=>gcd(j,m)===1);
 const basis=Array.from({length:m},(_,e)=>{const h=e%(m/2),sign=e>=m/2?-1:1;
   if(h<degree)return [[h,sign]];
   return Array.from({length:p-1},(_,i)=>[h-degree+i*extent,sign*(i%2?1:-1)]);});
 const exp=t=>t<0?-t-1:t;
 function canonical(v,h=0,sign=1){const c=new Map;
   for(const t of v)for(const [k,b]of basis[mod(h+sign*exp(t))])c.set(k,(c.get(k)||0)+(t<0?-b:b));
   return [...c].filter(([k,b])=>b!==0).sort((x,y)=>x[0]-y[0]).map(e=>e.join(':')).join('/');}
 function fingerprint(v){
   const all=v.map(t=>mod(exp(t)+(t<0?m/2:0)));
   if(!all.length)return '';
   return all.map(h=>all.map(e=>mod(e-h)).sort((a,b)=>a-b).join(',')).sort()[0];}
 const pureMemo=new Map;
 function pure(v){const f=fingerprint(v);if(pureMemo.has(f))return pureMemo.get(f);
   const base=canonical(v);let candidates=null;
   for(const j of U){let x=0,y=0;for(const t of v){const h=mod(exp(t)*j),sgn=t<0?-1:1;x+=sgn*W[h];y+=sgn*W[mod(-h)];}
     x=(x%q+q)%q;y=(y%q+q)%q;if(!y){if(x){candidates=[];break;}continue;}
     const e=log.get(x*pow(y,q-2)%q);
     if(e===undefined){candidates=[];break;}
     candidates=[];for(let h=e;h<m*j;h+=m)if(h%j===0){candidates=[h/j];break;}break;}
   const valid=(candidates||Array.from({length:m},(_,h)=>h)).some(h=>canonical(v,h,-1)===base);
   pureMemo.set(f,valid);return valid;}
 const rays=Array.from({length:m},(_,i)=>[i]),rayKeys=new Set(rays.map(x=>canonical(x)));
 const sub=(v,w)=>[...v,...w.map(t=>-t-1)];
 const pairMemo=new Map;
 function sameClass(v,w){const id=[fingerprint(v),fingerprint(w)].sort().join('|');if(pairMemo.has(id))return pairMemo.get(id);
   const prod=[];for(const t of v)for(const h of w){const e=mod(exp(t)-exp(h));prod.push((t<0)===(h<0)?e:-e-1);}
   const ok=pure(prod);pairMemo.set(id,ok);return ok;}
 function allowed(points){let first;for(let i=0;i<points.length;i++)for(let j=0;j<i;j++){const v=sub(points[i],points[j]);if(!canonical(v))return false;
   if(pure(v))continue;if(first&&!sameClass(first,v))return false;first??=v;}return true;}
 return {m,q,z,pure,canonical,sub,ray:v=>rayKeys.has(canonical(v)),allowed};
}
