// Exact residue graph on F25 = F5[j]/(j^2+2).
const q=5, mod=x=>(x%q+q)%q, val=(x,y)=>mod(x)+q*mod(y);
const norm=(i,j)=>mod((i%5-j%5)**2+2*(Math.floor(i/5)-Math.floor(j/5))**2);
const vertices=Array.from({length:25},(_,i)=>i);
const bit=i=>2**i, all=bit(25)-1;
const norms=vertices.map(i=>vertices.map(j=>norm(i,j)));
const rows=[];
for(let h=1;h<=4;h++){
 const sets=[];
 function go(S,left){
   if(S.length===7){sets.push(S.slice());return;}
   while(left.length>=7-S.length){const [x,...tail]=left;left=tail;go([...S,x],tail.filter(y=>norms[x][y]!==h));}
 }
 go([],vertices);let max=0,inter={};for(let i=0;i<sets.length;i++)for(let j=0;j<i;j++){let k=sets[i].filter(x=>sets[j].includes(x)).length;inter[k]=(inter[k]??0)+1;max=Math.max(k,max);}
 rows.push({h,maximum_cliques_avoiding_h:sets.length,largest_distinct_intersection:max,intersections:inter});}
console.log(JSON.stringify(rows,null,2));
