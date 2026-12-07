function checkCap(){
 const ids=Array.from({length:9},(_,i)=>i);
 const cap=ids.map(i=>Math.floor(i/3)===i%3?4:3);
 const graph=(i,j)=>Math.floor(i/3)===Math.floor(j/3)||i%3===j%3;
 const perSite=ids.map(i=>[true,false].map(b=>ids.filter(j=>i!==j&&graph(i,j)===b).reduce((q,j)=>q+cap[j],0)));
 const best={mixed:[0,1],other:[0,1],total:[0,1]};
 for(let m=1;m<512;m++){
   const w=cap.map((t,i)=>m>>i&1?t:0),s=w.reduce((a,b)=>a+b,0);
   let e=0,f=0;for(const i of ids)for(const j of ids)if(j<i){if(graph(i,j))e+=w[i]*w[j];else f+=w[i]*w[j];}
   for(const [k,x] of [["mixed",e],["other",f],["total",e+f]])if(x*best[k][1]>s*best[k][0])best[k]=[x,s];
 }
 if(perSite.flat().some(x=>x>14)||JSON.stringify(best)!==JSON.stringify({mixed:[198,30],other:[201,30],total:[399,30]}))throw Error("unexpected cap");
 return {perSite,best,nonemptySupports:511};
}
if(typeof module!=="undefined"&&require.main===module)process.stdout.write(JSON.stringify(checkCap(),null,2)+"\n");
