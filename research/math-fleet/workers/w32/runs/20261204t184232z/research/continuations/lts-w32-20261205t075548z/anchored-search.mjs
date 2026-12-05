function experiment(){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 const key=p=>p.join(",");
 const norm=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
 const noncol=P=>P.length>=3&&P.slice(2).some(c=>(P[1][0]-P[0][0])*(c[1]-P[0][1])!==(P[1][1]-P[0][1])*(c[0]-P[0][0]));
 const D=S=>{let R=Math.floor(Math.sqrt(Math.max(...S))),out=[];for(let x=-R;x<=R;x++)for(let y=-R;y<=R;y++)if(S.includes(x*x+y*y))out.push([x,y]);return out};
 const blocks=[[5,13],[29,61],[101,241],[401,997]].map(([a,b])=>Array.from({length:b-a+1},(_,i)=>a+i).filter(n=>n%4===1&&Array.from({length:Math.floor(Math.sqrt(n))-1},(_,j)=>j+2).every(d=>n%d!==0)));
 const hit=s=>blocks.filter(B=>B.some(p=>s%p===0)).length>=2;
 const ix=(A,B)=>A.filter(x=>B.has(x));
 function solve(S,t){
  const shell=D(S),points=new Map(),adj=shell.map(([x,y])=>new Set(shell.map(([u,v])=>{let a=[x+u,y+v],k=key(a);points.set(k,a);return k})));
  let nodes=0;
  function chooseA(P,B,start,cur){
   if(cur.length===t){
    if(!noncol(cur))return null;
    const histogram={};for(const a of cur)for(const b of B){let v=norm(a,b);if(!S.includes(v)||v===0)throw Error("bad spectrum");histogram[v]=(histogram[v]||0)+1}
    if(Object.keys(histogram).map(Number).reduce(gcd)!==1)return null;
    return {A:cur,B,histogram};
   }
   for(let i=start;i<=P.length-(t-cur.length);i++){let x=chooseA(P,B,i+1,[...cur,P[i]]);if(x)return x}return null;
  }
  function search(chosen,options,common){
   nodes++;const need=t-chosen.length;
   if(!need){const B=chosen.map(i=>shell[i]);if(!noncol(B))return null;const P=common.filter(k=>k!=="0,0").map(k=>points.get(k));if(!noncol([[0,0],...P]))return null;return chooseA(P,B,0,[[0,0]])}
   for(let k=0;k<=options.length-need;k++){
    let j=options[k],next=common===null?[...adj[j]]:ix(common,adj[j]);if(next.length<t)continue;
    let rest=need>1?options.slice(k+1).filter(v=>ix(next,adj[v]).length>=t):[];
    if(rest.length<need-1)continue;let r=search([...chosen,j],rest,next);if(r)return r;
   }return null;
  }
  let witness=search([],shell.map((_,i)=>i),null);return {S,t,nodes,witness};
 }
 let rows=[];
 for(let [base,t] of [[[505,533,565],4],[[505,533,565],5],[[265,1325,2385],6],[[65,101,109,145],7],[[65,101,109,145],6]]){
  let cand=t===4?[0]:Array.from({length:1024},(_,i)=>2*i+1).filter(v=>!base.includes(v)&&hit(v)&&D([v]).length);
  for(let v of cand){let S=[...base,...(v?[v]:[])].sort((a,b)=>a-b);if(S.reduce(gcd)===1)rows.push(solve(S,t))}
 }
 let base=[65,101,109,145], norms=new Set();
 for(let x=0;x<=64;x++)for(let y=0;y<=64;y++){let s=x*x+y*y;if(s<=4096&&s%2===1&&!base.includes(s))norms.add(s)}
 let extended=[...norms].sort((a,b)=>a-b).map(v=>solve([...base,v].sort((a,b)=>a-b),7));
 return {rows,extended};
}
console.log(JSON.stringify(experiment(),null,2));
