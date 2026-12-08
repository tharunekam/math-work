function bilateral(m,g){
 function ds(n){const d=[];for(let i=1;i<=n/i;i++)if(n%i==0){d.push(i);if(i!==n/i)d.push(n/i)}return d.sort((a,b)=>a-b)}
 const cache=new Map();const factors=n=>{if(!cache.has(n))cache.set(n,ds(n));return cache.get(n)};
 for(let k=1;k<=32;k++)for(let h=1;h<=5;h++)for(let tail=0;tail<=1;tail++)for(let inside=0;inside<=2;inside++){
   const f=t=>h+tail*t+(inside===0?0:inside===1?(t>=2?1:0):t*(t-1)/2);
   const upper=f(k)-k*k,N=m+g-upper;
   for(const A of factors(N)){const B=N/A,a=A-k,b=B-k;if(A>B)break;if(a<2||b*(1+k)+k+f(k)>=m)continue;
     let ok=true;for(let t=0;t<=k;t++){const L=m-f(t)+t*t;if(factors(L).some(x=>x>=2+t&&x<=a+t&&L/x>=2+t&&L/x<=b+t)){ok=false;break}}
     if(ok)return {m,g,k,h,tail,inside,a,b,required:Array.from({length:k+1},(_,t)=>m-f(t)+t*t)}
   }
 }return null
}
for(const [m,g] of [[780953,389655420],[1568,37806],[1565,37563]])console.log(JSON.stringify(bilateral(m,g)));
