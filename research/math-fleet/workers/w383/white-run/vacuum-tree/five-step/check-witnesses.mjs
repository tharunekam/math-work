// Node.js, no dependencies, all strings in increasing physical-site order.
function table(t,y){const n=4**t,mask=n-1;let f=Array.from({length:n},(_,i)=>i);for(let j=y.length-1;j>=0;j--)f=f.map(x=>{let p=x<<1;for(let m=0;m<t;m++)p^=(p>>>1)|(p>>>2);return ((x<<1)&mask)|((p&1)^Number(y[j]))});return f}
const P="011011011000011011101111111111101111111111100011000111111111110001100011000111000110111000000111", I="011011011000011011101111111111101100001111100111011011001110001111111110001100000011000000111011";
const expected=[[0,1],[10,7],[13,41],[177,142],[321,520,558,371]];
const eq=(a,b)=>a.length===b.length&&a.every((x,j)=>x===b[j]);
if(P.length!==96||I.length!==96||P===I)throw Error('witness shape');
for(let r=1;r<=5;r++){
 const s=expected[r-1],p=table(r,P),i=table(r,I);
 if(!p.every(x=>s.includes(x))||!i.every(x=>s.includes(x))||
    !eq(s.map(x=>i[x]),s)||!eq(s.map(x=>p[x]),s.map((_,j)=>s[(j+1)%s.length])))throw Error('monodromy '+r);
}
console.log(JSON.stringify({P,I,cycles:expected,allStates:expected.map((_,i)=>4**(i+1))},null,2));
