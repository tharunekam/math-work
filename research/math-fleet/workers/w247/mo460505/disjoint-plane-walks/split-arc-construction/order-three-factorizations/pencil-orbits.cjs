// Build the nine-triple pencils and partition them into literal order-three orbits.
function prepareFactorization(factors) {
 const edge=Array.from({length:14},()=>Array(14).fill(-1)),byMask=new Map(),move=Array(117);
 const g=x=>x===13?13:(3*x)%13;
 factors.forEach((row,c)=>row.forEach(([x,y],j)=>{edge[x][y]=edge[y][x]=26+7*c+j;}));
 for(let x=0;x<14;x++)for(let y=0;y<x;y++)move[edge[x][y]]=edge[g(x)][g(y)];
 const place=[];
 function visit(left,colors){
  if(!left){if(!byMask.has(colors))byMask.set(colors,[]);byMask.get(colors).push([...place].sort((a,b)=>a-b));return;}
  const first=left&-left,x=31-Math.clz32(first);left^=first;
  for(let todo=left;todo;todo&=todo-1){
   const bit=todo&-todo,y=31-Math.clz32(bit),id=edge[x][y],c=Math.floor((id-26)/7);
   if(colors>>c&1)continue;place.push(id);visit(left^bit,colors|(1<<c));place.pop();
  }
 }
 visit(16383,0);
 return {byMask,move};
}
function pencilOrbits(prep,lines){
 const {byMask,move}=prep;
 for(let i=0;i<26;i++){
  let m=0;for(let x=0;x<13;x++)if(lines[i]>>x&1)m|=1<<((3*x)%13);
  move[i]=lines.indexOf(m);if(move[i]<0)throw Error('section action');
 }
 const representatives=Array.from({length:117},(_,i)=>i).filter(i=>i<=move[i]&&i<=move[move[i]]);
 const orbits=[];
 function translate(row){return row.map(x=>move[x]).sort((a,b)=>a-b);}
 function compare(l,r){for(let k=0;k<9;k++)if(l[k]!==r[k])return l[k]-r[k];return 0;}
 for(let i=0;i<26;i++)for(let j=0;j<i;j++)if(!(lines[i]&lines[j])){
  for(const matching of byMask.get(8191^(lines[i]|lines[j]))??[]){
   const x=[j,i,...matching],y=translate(x);if(compare(x,y)>=0)continue;
   const z=translate(y);if(compare(x,z)>=0||x.filter(id=>y.includes(id)).length>1)continue;
   orbits.push([x,y,z]);
  }
 }
 return {orbits,representatives};
}

module.exports={prepareFactorization,pencilOrbits};
