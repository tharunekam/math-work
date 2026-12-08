function star(d,L,eng){
 const P=d.v.map(x=>L.findIndex(y=>JSON.stringify(x)===JSON.stringify(y))),N=P.length; if(P.some(x=>x<0))throw Error('unknown signature');
 const state=d.fullTables.map((rows,i)=>rows.map((opts,j)=>opts.map(([ab,ba,c5,c6,h])=>{
 const z=eng.O[P[i]][P[j]].find(s=>s.ab===ab&&s.ba===ba&&s.cm[0]===L[P[i]].inc[0]*L[P[j]].inc[0]&&s.cm[1]===c5&&s.cm[2]===c6&&s.h===h);if(!z)throw Error('missing state');return z;})));
 const memo=new Map(),result=Array.from({length:N},()=>[]);
 for(let i=1;i<N;i++)for(let j=i+1;j<N;j++){const key=[P[i],P[j]].join('/');if(!memo.has(key))memo.set(key,state[0][i].map(a=>state[0][j].map(b=>state[i][j].map(c=>eng.tri(P[0],P[i],P[j],a,b,c)))));result[i][j]=memo.get(key);}
 return result;
}
module.exports=star;
