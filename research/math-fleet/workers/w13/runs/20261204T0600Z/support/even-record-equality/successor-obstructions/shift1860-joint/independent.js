function compute(){
const N=p=>452n*(504n*p*p+1n)**2n+52n,A=p=>504n*p*p-1n,B=p=>168n*p*p+1n;
const forms=p=>[p,504n*p*p+1n,252n*p*p+1n,336n*p*p+1n,1008n*p*p+1n,12n*p-1n,12n*p+1n,1008n*p*p+11n,N(p)-1n,N(p)-3n,1008n*p*p-1n,1008n*p*p+5n,A(p),B(p)];
function assert(b){if(!b)throw Error("assertion failed")}
let cube=[];for(let p=1;p<=504;p++){let n=504*p*p-1;let x=Math.round(Math.cbrt(n));if(x**3===n&&504%(x+1)===0)cube.push(x+1)}assert(!cube.length);
let roots={};for(let q of [2,3,5,7,11,13,17,19,113]){let Q=BigInt(q);roots[q]=[];for(let r=1;r<q;r++){let p=BigInt(r);if([2,3,5,7,11,13].includes(q)&&N(p)%Q!==0n)continue;if(q===17&&![13n,15n].includes(N(p)%Q))continue;assert(B(p)%Q!==0n);if(A(p)%Q===0n){assert(q===5||q===113);roots[q].push(r)}else assert(q!==5)}}
let lifts={};for(let j of [165,1860,9205]){lifts[j]=[];for(let p=0n;p<25n;p++)if([2n,3n].includes(p%5n)&&(N(p)-BigInt(j))%25n===0n)lifts[j].push(Number(p))}assert(new Set(Object.values(lifts).flat()).size===6);
for(let p of [5n,38n,66n,47n,8n,1n])assert(A(p)%113n!==0n&&B(p)%113n!==0n);
assert(A(29n)%113n===0n&&B(29n)%113n!==0n&&forms(29n).slice(0,12).every(v=>v%113n!==0n));assert(forms(1n).every(v=>v%29n!==0n));
function triples(limit,minA,minB,minC,flags){let out=[0,0,0,0];for(let a=minA;a*minB*minC<=limit;a++)for(let b=minB;a*b*minC<=limit;b++)for(let c=minC;a*b*c<=limit;c++)out[flags(a,b,c)]++;return out}
let c1=triples(20,2,2,2,(a,b,c)=>(a>2?2:0)+(c>2?1:0)),c2=triples(1150,2,2,2,(a,b,c)=>(a>2?2:0)+(c>2?1:0)),c3=triples(267,2,1,1,a=>a>2?1:0),c4=[0,0,0,0],prime=0;
for(let a=2;a<=77;a++)for(let c=2;a*c<=77;c++){c4[(a>2?2:0)+(c>2?1:0)]++;if(a*c>=39)prime++}
let old=0,valid=0;for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++)for(let l=0;l<4;l++){if((i>>1)+(j>>1)>1||(i&1)+(j&1)+(k&1)>1)continue;let n=c1[i]*c2[j]*c3[k]*c4[l];old+=n;if((i>>1)+(j>>1)+(k>>1)+(l>>1)<=1&&(i&1)+(j&1)+(k&1)+(l&1)<=1)valid+=n}
return {compatible:valid,core_roots:roots,cube_small_hits:cube,excluded:old-valid,five_lifts:lifts,prime_forcing:prime,prior_combinations:old,profiles:c4.reduce((a,b)=>a+b,0)}
}
console.log(JSON.stringify(compute()));
