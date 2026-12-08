"use strict";
function firstProgressionAbove(C, coefficient, d, t, low, high){
 const step=39936n,least=low+(13313n-low%step+step)%step;
 if(least>high)return least;
 const last=high-(high%step-13313n+step)%step;
 const divisor=BigInt(d??1),degree=t+(d?1:0);
 const limit=C/coefficient,n=limit/divisor,hex=n.toString(16);
 const digits=Math.min(13,hex.length),leading=parseInt(hex.slice(0,digits),16);
 const shift=4*(hex.length-digits),carry=shift%degree;
 const approximate=Math.pow(leading*2**carry,1/degree)*2**((shift-carry)/degree);
 // The approximation chooses only a starting point. Every return has exact 
 // neighboring progression comparisons (or the exact stated interval boundary).
 let r=Number.isFinite(approximate)?BigInt(Math.floor(approximate)):least;
 r=r<least?least:r>last?last:r-(r-least)%step;
 const power=BigInt(t),value=x=>(d?divisor*x-1n:1n)*x**power;
 if(value(r)<=limit){do{r+=step;}while(r<=last&&value(r)<=limit);}
 else{while(r>least&&value(r-step)>limit)r-=step;}
 return r;
}
module.exports={firstProgressionAbove};
