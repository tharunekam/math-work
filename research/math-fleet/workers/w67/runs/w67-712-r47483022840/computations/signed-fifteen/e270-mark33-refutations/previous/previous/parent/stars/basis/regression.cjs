function control(verify){
 const bad=(f)=>{try{f();return false;}catch{return true;}};
 if(!bad(()=>verify({variables:1,clauses:[[1]]},[[]])))throw Error('accepted unfinished SAT instance');
 if(!bad(()=>verify({variables:2,clauses:[[1,2],[-1,-2]]},[[1],[]])))throw Error('accepted invalid unit');
 if(!bad(()=>verify({variables:2,clauses:[[1],[-1]]},[[2]])))throw Error('missing ending accepted');
 if(!verify({variables:2,clauses:[[1,2],[1,-2],[-1,2],[-1,-2]]},[[1],[]]).verified)throw Error('true split rejected');
 let count=0,valid=0;
 for(let m=0;m<256;m++){
   const all=[[1],[-1],[2],[-2],[1,2],[-1,2],[1,-2],[-1,-2]],clauses=all.filter((c,i)=>m&(1<<i));
   const models=[0,1,2,3].filter(a=>clauses.every(c=>c.some(l=>!!(a&(1<<(Math.abs(l)-1)))===(l>0))));
   for(let p of [[[]],[[1],[]],[[-1],[]],[[2],[]],[[-2],[]]]){count++;let ok;try{ok=verify({variables:2,clauses},p).verified;}catch{ok=false;}if(ok&&models.length)throw Error('RUP accepted a satisfiable control');if(ok)valid++;}
 }return {smallProofs:count,accepted:valid,invalidPositive:0};
}
module.exports=control;
