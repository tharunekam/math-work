// A group consists of numbers sharing a common quotient q after removing
// four low bits. Store its low digits as a 16-bit subset. Each group has
// at most two successor groups. Their masks depend only on q modulo 4.
const tick=(b,x)=>(x>>>1)^(x|(2*x+b));
const bits=m=>Array.from({length:16},(_,r)=>r).filter(r=>m&(1<<r));
const child=(m,q)=>{
 const pair=[0,0];
 for(const r of bits(m))for(const b of [0,1]){
  const a=tick(b,16*q+r)%32;
  pair[Math.floor(a/16)]|=1<<(a%16)
 }
 return pair;
};
const todo=[0,...Array.from({length:16},(_,i)=>1<<i)],seen=new Set(todo),choices={};
for(let i=0;i<todo.length;i++){
 const m=todo[i];choices[m]=[0,1,2,3].map(q=>child(m,q));
 for(const g of choices[m].flat())if(!seen.has(g)){seen.add(g);todo.push(g)}
}
let weight=Object.fromEntries(todo.map(m=>[m,bits(m).length])),iterations=0;
for(;;){
 const v={};
 for(const m of todo){const worst=Math.max(...choices[m].map(([a,b])=>weight[a]+weight[b]));v[m]=Math.max(weight[m],Math.ceil(16*worst/21))}
 if(todo.every(m=>v[m]===weight[m]))break;
 if(++iterations>200)throw Error("weight stabilisation");
 weight=v;
}
let contexts=0;
for(const m of todo)for(let q=0;q<4096;q++){
 const k=Math.floor(tick(0,16*q)/32);
 const direct=new Set(bits(m).flatMap(r=>[tick(0,16*q+r),tick(1,16*q+r)]));
 const pair=choices[m][q%4];
 const coded=new Set(pair.flatMap((a,j)=>bits(a).map(s=>16*(2*k+j)+s)));
 if(direct.size!==coded.size||[...direct].some(x=>!coded.has(x)))throw Error("group transition");
 if(16*(weight[pair[0]]+weight[pair[1]])>21*weight[m])throw Error("contraction");
 contexts++;
}
console.log(JSON.stringify({active_nonempty_masks:todo.length-1,iterations,contexts,initial_white_weight:weight[1],initial_black_weight:weight[2],singleton_max:Math.max(...Array.from({length:16},(_,i)=>weight[1<<i])),weight,choices},null,2));