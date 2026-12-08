function classifyFibSquareCollisions(T=32,A=16,B=16){
 // Pairs [u,v] represent u+v*phi in Z[phi], phi^2=phi+1.
 const z=[0n,0n],one=[1n,0n],phi=[0n,1n],inv=[-1n,1n],sqrt5=[-1n,2n];
 const plus=(x,y)=>[x[0]+y[0],x[1]+y[1]],minus=(x,y)=>[x[0]-y[0],x[1]-y[1]];
 const times=(x,y)=>[x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1]];
 function power(k){let q=one;for(let i=0;i<Math.abs(k);i++)q=times(q,k<0?inv:phi);return q;}
 function sign(x){const c=2n*x[0]+x[1],d=x[1];if(c===0n&&d===0n)return 0;
   if(c>=0n&&d>=0n)return 1;if(c<=0n&&d<=0n)return -1;
   const sq=c*c-5n*d*d;if(sq===0n)throw Error("irrationality");
   return (c>0n?1:-1)*(sq>0n?1:-1);}
 const err=times([7n,0n],power(-2*T));
 let cells=0,excluded=0;const survivors=[];
 for(let h=-5;h<=2;h++){const k=times(sqrt5,power(h));
   const expr=(a,b)=>plus(minus(times(k,minus(one,a===null?z:power(-a))),one),b===null?z:power(-2*b));
   for(let a=1;a<=A+1;a++)for(let b=1;b<=B+1;b++){cells++;
     const lo=expr(a,b>B?null:b),hi=expr(a>A?null:a,b);
     if(sign(minus(hi,lo))<0)throw Error("bad interval");
     if(sign(minus(lo,err))>0||sign(plus(hi,err))<0){excluded++;continue;}
     survivors.push({h,a:a>A?">"+A:a,b:b>B?">"+B:b});
   }
 }
 const fib=[0n,1n];for(let i=2;i<=2*T+8;i++)fib.push(fib[i-1]+fib[i-2]);
 let tried=0,systematic=0;const exceptional=[];
 for(let t=3;t<T;t++)for(let j=2;j<t;j++){const d=fib[t]**2n-fib[j]**2n;
   for(let i=3;fib[i]-fib[i-1]<=d;i++)for(let s=2;s<i;s++){tried++;
      if(fib[i]-fib[s]!==d)continue;
      if(j===t-2&&((i===2*t-1&&s===i-2)||(i===2*t&&s===i-1)))systematic++;
      else exceptional.push({i,s,t,j,delta:String(d),sum:String(fib[i]+fib[j]**2n)});
   }
 }
 return {T,A,B,large_t_cells:cells,eliminated:excluded,survivors,small_t_comparisons:tried,small_systematic:systematic,small_exceptional:exceptional,exit:0};
}
if(typeof module!=="undefined")module.exports={classifyFibSquareCollisions};
if(typeof require!=="undefined"&&require.main===module)console.log(JSON.stringify(classifyFibSquareCollisions(),null,2));
