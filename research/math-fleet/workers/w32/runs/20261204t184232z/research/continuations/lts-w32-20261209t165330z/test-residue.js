// Finite exact integer tests of row and CRT residue lower bounds.
function test(){
const mod=(a,m)=>(a%m+m)%m,gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),omega=L=>{let w=0;for(let p=2;p<=L;p++)if(L%p===0){w++;while(L%p===0)L/=p;}return w};
let seed=314159265;const rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%k};
let cases=0,unitCases=0,narrowCases=0,pairs=0;
for(let L of [3,5,7,9,11,15,21,25,27,35,45,49,63,75,105])for(let z=0;z<180;z++){
let t=1+rnd(17),y=rnd(41)-20,offset=rnd(201)-100,J=[...new Set(Array.from({length:1+rnd(20)},()=>rnd(81)-40))],I=[...new Set(Array.from({length:1+rnd(32)},()=>offset+rnd(5*L*L+1)))];
if(z%3===0){t=1;y=rnd(9)-4;I=I.map(s=>mod(s,2*L-1)-L+1-y);I=[...new Set(I)]}
if(z%3===1){if(gcd(t,L)!==1)t=1;I=I.filter(s=>gcd(y+t*s,L)===1)}
if(!I.length||!J.length)continue;let classes=new Map(),K=new Set();
for(let s of I){let r=mod((y+t*s)**2,L*L);classes.set(r,(classes.get(r)||0)+1);let row=new Set(J.map(j=>L*L*(2*j-s)**2+(y+t*s)**2));if(row.size<Math.ceil(J.length/2))throw Error("row");for(let d of row)K.add(d);pairs+=J.length}
let C=Math.max(...classes.values());if(K.size<Math.ceil(I.length/C)*Math.ceil(J.length/2))throw Error("actual partition bound");
if(I.every(s=>Math.abs(y+t*s)<L)){if(C>2)throw Error("narrow bound");narrowCases++}
if(gcd(t,L)===1&&I.every(s=>gcd(y+t*s,L)===1)){let W=Math.max(...I)-Math.min(...I);if(C>2**omega(L)*(Math.floor(W/(L*L))+1))throw Error("CRT bound");unitCases++}
cases++;
}
return {cases,unitCases,narrowCases,pairs,maxArithmetic:"Number integers below 2^53; construction/replay use BigInt"};
}
console.log(JSON.stringify(test(),null,2));
