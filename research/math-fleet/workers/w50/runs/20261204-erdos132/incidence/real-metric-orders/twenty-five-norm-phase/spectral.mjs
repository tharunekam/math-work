const mod=x=>(x%5+5)%5;
const pack=(x,y)=>mod(x)+5*mod(y);
const V=Array.from({length:25},(_,i)=>i);
const H=V.filter(i=>mod((i%5)**2+2*Math.floor(i/5)**2)===1);
const add=(u,v)=>pack(u%5+v%5,Math.floor(u/5)+Math.floor(v/5));
let col=V.map(x=>+(x===0)), powers=[col];
for(let k=1;k<=4;k++){col=V.map(x=>H.reduce((s,v)=>s+col[add(x,v)],0));powers.push(col);}
// The four nonconstant eigenvalues are the roots of (X^2+3X+1)(X^2-2X-4).
const coefficient=[-4,-14,-9,1,1];
const pA=V.map(x=>coefficient.reduce((n,a,k)=>n+a*powers[k][x],0));
if(!pA.every(x=>x===44))throw Error('matrix identity failed: '+pA);
const rows=[];
for(let t=0;t<=15;t++)for(let u=0;u+t<=25;u++){
 const s=2*t+u;
 if(!s)continue;
 // lambda < 13/4, hence 200E <= 11s^2 + 325(s+2t).
 const incidence=11*t+3*u,spectral=11*s*s+325*(s+2*t);
 if(incidence>=5*s+1 && spectral>=200*(5*s+1))rows.push({t,u,s,incidence,spectral});
}
if(rows.length)throw Error("unexcluded five-hue case");
console.log(JSON.stringify({directions:H,polynomial_ascending:coefficient,matrix_column:pA,surviving_five_abundant_cases:rows},null,2));
