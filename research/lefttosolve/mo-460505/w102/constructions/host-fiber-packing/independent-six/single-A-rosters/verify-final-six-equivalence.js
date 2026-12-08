// Verify explicit projective equivalences among the six connected W102 cases.
// Inputs: FULL-ROSTER-PROPAGATION.md at cbe2a9d6cbe3771191c30660d707bf84df6d453e.
const pow=Array.from({length:7},(_,i)=>3**i);
const vec=x=>pow.map(q=>Math.floor(x/q)%3);
const label=x=>x.reduce((a,v,i)=>a+v*pow[i],0);
const can=x=>Math.min(label(x),label(x.map(v=>(3-v)%3)));
const A=pow.slice(0,6);
const L={
  1:[[0,729],[1,733],[8,823],[7,851],[5,1063],[3,1053],[9,1246]],
  5:[[0,729],[1,733],[8,823],[7,849],[5,1063],[3,1053],[10,1083]]
};
const cases=[
 [1,[316,353,449,998,1328,1367,1437],1430],
 [1,[290,433,449,1133,1277,1328,1392],1430],
 [5,[131,395,456,765,884,1158,1447],1301],
 [5,[361,403,440,1003,1157,1352,1447],834],
 [5,[161,366,455,765,889,1208,1392],1301],
 [5,[391,398,466,1003,1208,1357,1391],834]
];
function match(v){
 if(!v.length)return [[]];
 let a=v[0],rest=v.slice(1),out=[];
 for(const b of rest)for(const m of match(rest.filter(x=>x!==b)))out.push([[a,b],...m]);
 return out;
}
const M=match([0,1,2,3,4,5]);
const ordered=x=>JSON.stringify([...x].sort((a,b)=>a-b));
const maps=[
 [0,1,[5,1,4,3,2,0],[2,1,2,1,2,2],[1,0,1,0,1,1]],
 [2,3,[2,5,0,4,3,1],[1,2,1,2,2,2],[0,1,0,1,1,1]],
 [2,4,[5,2,1,4,3,0],[1,2,2,2,2,1],[0,1,1,1,1,0]],
 [2,5,[1,0,5,3,4,2],[2,2,1,1,1,1],[1,1,0,0,0,0]]
];
const assert=(v,msg)=>{if(!v)throw Error(msg)};
for(const [i,j,perm,sign,u] of maps){
 const [ri,yi,pi]=cases[i], [rj,yj,pj]=cases[j];
 assert(new Set(perm).size===6 && sign.every(s=>s===1||s===2),"invertibility");
 function f(x){let v=vec(x);return can([...perm.map((a,b)=>(sign[b]*v[a]+v[6]*u[b])%3),v[6]])}
 assert(ordered(A.map(f))===ordered(A),"universal axes");
 assert(ordered(yi.map(f))===ordered(yj),"Y");
 assert(f(pi)===pj,"anchor");
 const dest=new Map(L[rj].map(([m,x])=>[x,m]));
 for(const [m,x] of L[ri]){
   const t=dest.get(f(x));
   assert(t!==undefined,"L point");
   const source=M[m].map(e=>e.map(a=>A.indexOf(f(A[a]))).sort((a,b)=>a-b).join(",")).sort().join(";");
   const target=M[t].map(e=>e.join(",")).sort().join(";");
   assert(source===target,"matching labels");
 }
 console.log(i+" -> "+j+" verified (A, L, matching labels, Y, p)");
}
