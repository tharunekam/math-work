const phase=g=>[(g&1),!!g].join(",");
function advance(g,input){return (g&1)*2+(input^Number(!!g))}
function left(b,i){return i===0?2+b:i===1?1:0}
function right(b,i){return i===0?(1-b)*2+b:i===1?2+b:i===2?1:0}
function lower(f,b,i){return advance(f(b,i+1),f(b,i)&1)}
for(const f of [left,right])for(const b of [0,1])for(let j=0;j<129;j++)if(lower(f,b,j)!==f(1-b,j))throw Error("lower does not interchange the two sheets");
function runStep(s,b){let x=0;return s.map(g=>{x=advance(g,b);b=g&1;return x})}
function same(a,b){return a.every((x,i)=>b[i]===x)}
const records=[];for(const k of [1,2,3,4,5,6,7,8,9,10,16,32,64,128]){const flag=k%2;
let A=Array.from({length:k},(_,i)=>left(flag,i)),B=Array.from({length:k},(_,i)=>right(flag,i));
let tests=0;const limit=k<=10?2**k:64;for(let word=0;word<limit;word++){let a=A,b=B;
for(let t=0;t<k;t++){if(t===k-1&&same(a,b))throw Error("early collapse");const c=k<=10?(word>>t&1):(((word+1)*2654435761>>>((7*t)%31))&1);a=runStep(a,c);b=runStep(b,c)}
if(!same(a,b))throw Error("late collapse");tests++}records.push({k,tests})}
console.log(JSON.stringify({expected:"every tested input distinguishes at k-1, and synchronizes at k",records},null,2));
