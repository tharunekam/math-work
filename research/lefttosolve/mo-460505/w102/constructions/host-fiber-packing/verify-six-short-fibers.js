// Exact independent physical-point replay of the six-short-fiber lemma.
const p = Array.from({length:27},(_,i)=>[Math.floor(i/9),Math.floor(i/3)%3,i%3]);
const D=[[1,0,0],[0,1,0],[0,0,1],[1,1,1]];
const mod=x=>(x%3+3)%3;
const assert=(x,m)=>{if(!x)throw Error(m)};
const diffForbidden=(a,b)=>D.some(d=>[1,2].some(k=>d.every((v,i)=>mod(a[i]-b[i]-k*v)===0)));
const affineCap=A=>{for(let i=0;i<A.length;i++)for(let j=0;j<i;j++){
if(diffForbidden(A[i],A[j]))return false;
for(let k=0;k<j;k++)if(A[i].every((v,l)=>mod(v+A[j][l]+A[k][l])===0))return false;
}return true;};
const caps=[];const hist=Array(10).fill(0);
// Every candidate has at most one z for each (x,y), because e3 is forbidden.
for(let code=0;code<4**9;code++){
let c=code,A=[];for(let i=0;i<9;i++){let z=c%4;c=Math.floor(c/4);if(z<3)A.push(p[3*i+z]);}
if(affineCap(A)){caps.push(A);hist[A.length]++;}
}
assert(JSON.stringify(hist.slice(0,7))===JSON.stringify([1,27,243,864,1080,162,27]),"cap counts");
assert(hist.slice(7).every(x=>x===0),"no size seven");
const key=A=>A.map(x=>x.join("")).sort().join(",");
const C=caps.find(A=>A.length===6);
const translates=new Set(p.map(t=>key(C.map(x=>x.map((v,i)=>mod(v+t[i]))))));
assert(translates.size===27,"distinct translates");
assert(caps.filter(A=>A.length===6).every(A=>translates.has(key(A))),"translation classification");
const q=[[1,0],[0,1],[1,1],[1,2]];
const lift=(A,i)=>A.map(x=>x.concat(q[i]));
const atInfinity=D.map(d=>d.concat([0,0]));
function collinear(a,b,c){
 for(let e=1;e<=2;e++)for(let f=1;f<=2;f++)
 if(a.every((v,i)=>mod(v+e*b[i]+f*c[i])===0))return true;
 return false;
}
function cap(A){for(let i=0;i<A.length;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)
 if(collinear(A[i],A[j],A[k]))return false;
 return true;
}
const base=atInfinity.concat(lift(C,0),lift(C,1));assert(cap(base),"base cap");
const B=caps.filter(A=>cap(base.concat(lift(A,2))));
const E=caps.filter(A=>cap(base.concat(lift(A,3))));
const pairs={};for(const b of B)for(const e of E)if(cap(base.concat(lift(b,2),lift(e,3)))){
 const k=b.length+","+e.length;pairs[k]=(pairs[k]||0)+1;
 assert(b.length+e.length<=4,"bound");
 assert(!b.length||!e.length||(b.length===1&&e.length===1),"both nonempty");
}
const expected={"0,0":1,"0,1":8,"0,2":24,"0,3":32,"0,4":16,"1,0":8,"1,1":16,"2,0":24,"3,0":32,"4,0":16};
assert(Object.keys(pairs).length===Object.keys(expected).length&&Object.keys(expected).every(k=>pairs[k]===expected[k]),"pair histogram");
const result={cap_histogram:hist,normalized_six:C,translations:translates.size,remaining_single_fiber_caps:[B.length,E.length],pair_histogram:pairs};

console.log(JSON.stringify(result,null,2));
