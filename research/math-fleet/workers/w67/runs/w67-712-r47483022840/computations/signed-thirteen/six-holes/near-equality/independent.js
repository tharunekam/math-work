function independentlyEncodeSixHoleColours(){
 const degreePatterns=[[3,1,1,1,1,1,1,1,1,1],[2,2,1,1,1,1,1,1,1,1]];
 const answer=new Set(),perms=[];
 function permutations(words,used){
  if(used===63){perms.push(words);return;}
  for(let i=0;i<6;i++)if(!(used>>i&1))permutations(words.concat(i),used|1<<i);
 }
 permutations([],0);
 for(const ds of degreePatterns){
  // Assign each outsider an unordered set of colour slots, at most one per colour.
  // Hole slots 0/1 share tight vertex 0, slots 2/3 share tight 1, slots 4/5 tight 2.
  const slotTypes=Array.from({length:64},(_,i)=>i).filter(mask=>[3,12,48].every(pair=>(mask&pair)!==pair));
  const pop=word=>word.toString(2).replaceAll("0","").length;
  const cap=Array(6).fill(2),chosen=Array(10).fill(0);
  function assign(v){
   if(v===10){
    if(cap.some(x=>x!==0))return;
    const s=ds[0]===3?1:2,words=chosen.concat([3,12,48]);let canonical=null;
    for(const p of perms){
      const transformed=words.map(word=>{
       let out=0;for(let k=0;k<6;k++)if(word>>k&1)out|=1<<p[k];return out;
      });
      const ordered=transformed.slice(0,s).sort((a,b)=>a-b).concat(transformed.slice(s).sort((a,b)=>a-b));
      const key=s+"|"+ordered.map(n=>String(n).padStart(2,"0")).join("-");
      if(canonical===null||key<canonical)canonical=key;
    }
    answer.add(canonical);return;
   }
   const minimum=v&&ds[v]===ds[v-1]?chosen[v-1]:0;
   for(const mask of slotTypes){
    if(mask<minimum||pop(mask)!==ds[v])continue;
    let possible=true;for(let i=0;i<6;i++)if((mask>>i&1)&&cap[i]===0)possible=false;
    if(!possible)continue;chosen[v]=mask;
    for(let i=0;i<6;i++)cap[i]-=mask>>i&1;
    assign(v+1);
    for(let i=0;i<6;i++)cap[i]+=mask>>i&1;
   }
  }
  assign(0);
 }
 return [...answer].sort();
}
module.exports=independentlyEncodeSixHoleColours;
