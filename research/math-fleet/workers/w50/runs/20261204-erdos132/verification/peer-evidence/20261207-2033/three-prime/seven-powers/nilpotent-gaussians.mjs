export function nilRing(){
 const mod=x=>(x%7+7)%7, Z=()=>Array(14).fill(0);
 function mono(i,j){const a=Z(),h=(i%4+4)%4;a[(h%2)*7+mod(j)]=h>=2?6:1;return a;}
 const mul=(x,y)=>{const z=Z();for(let i=0;i<14;i++)if(x[i])for(let j=0;j<14;j++)if(y[j]){const h=(i>=7)+(j>=7),k=7*(h%2)+(i+j)%7;z[k]=mod(z[k]+(h===2?-1:1)*x[i]*y[j]);}return z;};
 const inc=(x,y,s=1)=>x.map((v,i)=>mod(v+s*y[i])),bar=x=>x.map((_,i)=>mod((i>=7?-1:1)*x[(i>=7?7:0)+mod(-i)]));
 const rays=Array.from({length:28},(_,i)=>mono(i%4,Math.floor(i/4))),cache=new Map;
 function phase(v){let id=v.join(''),v0=cache.get(id);if(v0!=null)return v0;
 const b=bar(v),yes=rays.some(u=>mul(u,b).every((x,i)=>x===v[i]));cache.set(id,yes);return yes;}
 const cls=new Map;function common(u,v){let id=[u.join(''),v.join('')].sort().join('|');if(!cls.has(id))cls.set(id,phase(mul(u,bar(v))));return cls.get(id);}
 function allowed(S){let f;for(let i=0;i<S.length;i++)for(let j=0;j<i;j++){const v=inc(S[i],S[j],-1);if(phase(v))continue;if(f&&!common(f,v))return false;f??=v;}return true;}
 return {mono,mul,inc,bar,phase,common,allowed,Z};
}