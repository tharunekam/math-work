function datum(P,L,eng,kept,shell){
 const root=P[0],allowed=eng.O[root].map((states,id)=>states.filter((s,k)=>kept.some(([j,r])=>j===id&&k===r)));
 const table=P.map((u,i)=>P.map((v,j)=>{
    if(i>=j)return [];
    const a=i===0?allowed[v]:eng.O[u][v];
    const keep=a.filter(s=>s.cm[0]===L[u].inc[0]*L[v].inc[0]&&(!i||allowed[u].some(x=>allowed[v].some(y=>eng.tri(root,u,v,x,y,s)))));
    return [...new Set(keep.map(s=>[s.ab,s.ba,s.cm[1],s.cm[2],s.h].join()))].map(s=>s.split(',').map(Number));
 }));
 return {v:P.map(i=>L[i]),fullTables:table,shell};
}
module.exports=datum;
