
function canonicalDirected(rows){
  const n=rows.length;
  function pop(mask){let c=0;for(;mask;mask&=mask-1)c++;return c;}
  const incoming=rows.map((_,i)=>rows.reduce((mask,row,j)=>mask|((row&(1<<i))?1<<j:0),0));
  function rank(keys){const names=[...new Set(keys)].sort();return keys.map(s=>names.indexOf(s));}
  let colors=rank(rows.map((r,i)=>pop(r)+","+pop(incoming[i])));
  for(;;){
    const next=rank(rows.map((r,i)=>{
      const out=[],ins=[];for(let j=0;j<n;j++){
        if(r&(1<<j))out.push(colors[j]);if(incoming[i]&(1<<j))ins.push(colors[j]);
      }
      return [colors[i],out.sort((a,b)=>a-b).join(","),ins.sort((a,b)=>a-b).join(",")].join("/");
    }));
    const oldCount=new Set(colors).size,newCount=new Set(next).size;colors=next;
    if(oldCount===newCount)break;
  }
  const groups=[...new Set(colors)].sort((a,b)=>a-b).map(c=>colors.map((v,i)=>v===c?i:-1).filter(i=>i>=0));
  const sorted=groups.flat(),order=[],oldToNew=Array(n).fill(-1);
  let minimum=null,best=null,leaves=0;
  function visit(index,used){
    if(index===n){
      const mapped=order.map(old=>{
        let mask=0;
        for(let bits=rows[old];bits;bits&=bits-1)mask|=1<<oldToNew[31-Math.clz32(bits&-bits)];
        return mask;
      });
      const key=mapped.map(x=>x.toString(16).padStart(3,"0")).join("");leaves++;
      if(minimum===null||key<minimum){minimum=key;best=mapped;}
      return;
    }
    const color=colors[sorted[index]];
    for(let old=0;old<n;old++)if(colors[old]===color&&!(used&(1<<old))){
      order.push(old);oldToNew[old]=index;visit(index+1,used|(1<<old));oldToNew[old]=-1;order.pop();
    }
  }
  visit(0,0);return {key:minimum,rows:best,leaves};
}
function fromRows(rows){
  const n=rows.length,ordinary=[],degrees=Array(n).fill(0);
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
    const triple=(1<<a)|(1<<b)|(1<<c);
    if([a,b,c].some(v=>(rows[v]&(triple^(1<<v)))===(triple^(1<<v))))continue;
    ordinary.push(triple);degrees[a]++;degrees[b]++;degrees[c]++;
  }
  return {ordinary,rows,degrees};
}

module.exports={canonicalDirected,fromRows};
