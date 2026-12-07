function enumeratePerfectMatchingSignatures(){
 const choose2=x=>x*(x-1)/2,configurations=[];
 function generateHist(degree,remaining,forks,arcs,counts){
  if(degree===5){
   const h=counts.concat(remaining);
   if(forks+10*remaining!==88||arcs+5*remaining<48)return;
   if(h[3]>h[2]+4*h[4])return;
   configurations.push(h);return;
  }
  for(let k=0;k<=remaining;k++)generateHist(degree+1,remaining-k,forks+k*choose2(degree),arcs+k*degree,counts.concat(k));
 }
 generateHist(1,12,0,0,[0]);
 const groups=[];
 for(const histogram of configurations){
  const ds=Array.from({length:6},(_,i)=>i).filter(i=>histogram[i]);
  const signatures={};
  for(const degree of ds){
   let patterns=[];
   function build(k,current,weight,total){
     if(k===ds.length){if(weight===22-choose2(degree)&&total>=4&&total+degree<=11)patterns.push(current);return;}
     const degreeSource=ds[k],cap=histogram[degreeSource]-Number(degreeSource===degree);
     for(let n=0;n<=cap;n++){
      const w=weight+n*(degreeSource-1),ind=total+n;
      if(w>22-choose2(degree)||ind>11-degree)break;
      build(k+1,current.concat(n),w,ind);
     }
   }
   build(0,[],0,0);
   signatures[degree]=patterns;
  }
  const blocks=[];
  for(const degree of ds){
   const options=signatures[degree],amount=histogram[degree],items=[];
   function assign(begin,left,selected,totals){
    if(left===0){items.push({selected,totals});return;}
    for(let j=begin;j<options.length;j++){
      const next=totals.map((n,i)=>n+options[j][i]);
      if(next.some((n,i)=>n>ds[i]*histogram[ds[i]]))continue;
      assign(j,left-1,selected.concat(j),next);
    }
   }
   assign(0,amount,[],ds.map(()=>0));blocks.push(items);
  }
  const completed=[];
  function combine(k,chosen,totals){
   if(k===blocks.length){if(ds.every((degree,i)=>totals[i]===degree*histogram[degree]))completed.push(chosen);return;}
   for(const block of blocks[k]){
    const next=totals.map((n,i)=>n+block.totals[i]);
    if(next.some((n,i)=>n>ds[i]*histogram[ds[i]]))continue;
    combine(k+1,chosen.concat([block.selected]),next);
   }
  }
  combine(0,[],ds.map(()=>0));
  groups.push({histogram,ds,signatures,types:completed});
 }
 return groups;
}
module.exports=enumeratePerfectMatchingSignatures;
