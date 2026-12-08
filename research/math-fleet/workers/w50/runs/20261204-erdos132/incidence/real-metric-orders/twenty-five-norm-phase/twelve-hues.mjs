// F25 = F5[j]/(j^2+2). Vertex 25 is the second endpoint at digit zero.
const mod = x => (x % 5 + 5) % 5;
const V = Array.from({length:25}, (_,i)=>i);
const pack = (x,y) => mod(x)+5*mod(y);
const sub = (a,b) => pack(a%5-b%5, Math.floor(a/5)-Math.floor(b/5));
const dot = (a,b) => mod((a%5)*(b%5)+2*Math.floor(a/5)*Math.floor(b/5));
const b = i => 2**i;
const norms = V.map(x=>V.map(y=>dot(sub(x,y),sub(x,y))));

const T=[0,1,2,3,6,13,15,22], A=[8,7,7,8,8,1,1,8];
const mul=(a,b)=>pack((a%5)*(b%5)-2*(a/5|0)*(b/5|0),(a%5)*(b/5|0)+(b%5)*(a/5|0));
const conj=x=>pack(x%5,-(x/5|0));
const E=V.filter(x=>norms[0][x]===1);
let setMaps=0,axisMaps=0;
for(const o of T)for(const u of E)for(const conjugate of [false,true]){
 const g=x=>mul(u,conjugate?conj(x):x);
 const images=T.map(x=>g(sub(mul(2,x),mul(2,o))));
 if(images.some(x=>!T.includes(x)))continue;
 setMaps++;
 if(A.every((v,i)=>{const a=g(v),target=A[T.indexOf(images[i])];return a===target||sub(0,a)===target;}))axisMaps++;
}
let triples=0,fours=0,threeCases=0,fourCases=0;
for(let t=0;t<=8;t++)for(let c=t;c<=25;c++){
 const s=c+t,r=25-c;if(s<=0)continue;
 threeCases++;
 // Mark the thin norm H. On eight doubled digits its complement has at
 // most 26 edges because any eight digits have at least two H-edges.
 const old=t===8?26:t*(t-1)/2;
 const fullDifference=-75+6*t+old-6*r+r*(r-1)/2;
 const bound=Math.min(s*(s-1)/2-t,12*s+fullDifference);
 if(bound>12*s)triples++;
}
for(let t=0;t<=7;t++)for(let c=t;c<=25;c++){
 const s=c+t,r=25-c,u=c-t;if(!s)continue;
 fourCases++;
 const inT=Math.floor(3*t/2);
 const inR=Math.min(r*(r-1)/2,Math.floor((11*r*r+325*r)/200));
 const difference=-25+2*t+inT-2*r+inR;
 const bound=Math.min(Math.floor((11*s*s+325*(s+2*t))/200),Math.floor((21*t+6*u)/2),s*(s-1)/2-t,4*s+difference);
 if(bound>4*s)fours++;
}
if(setMaps!==4||axisMaps!==0||triples||fours)throw Error("nonempty upper endpoint");
console.log(JSON.stringify({setMaps,axisMaps,three_four_hue_banks:{size_cases:threeCases,surpluses:triples},one_four_hue_bank_after_t_le_seven:{size_cases:fourCases,surpluses:fours}},null,2));
