// Explicit finite replay of the large-anchor / far-pair algebra and sharp coset example.
function sums(row,h){
  const seen=new Set(), keys=[];
  function visit(start,k,total){if(!k){if(seen.has(total))return false;seen.add(total);return true;}
    for(let i=start;i<row.length;i++)if(!visit(i,k-1,total+row[i]))return false;
    return true;}
  return visit(0,h,0);
}
function test(h){
  let admissible=0,grafts=0,sharp=0;
  for(let mask=0;mask<(1<<9);mask++){
    const F=Array.from({length:9},(_,i)=>i+1).filter((_,i)=>mask>>i&1);
    if(F.length>4||!sums(F,h))continue;
    for(let x=0;x<=10;x++){
      if(F.includes(x)||!sums([...F,x],h))continue; admissible++;
      const T=Math.max(1,x,...F),a=(h*h+2)*(T+1);
      for(let k=1;k<h;k++){
        const d=k*(x-a),y=(5*h*h+2)*a,z=y+d,after=[...F,a,y,z];
        if(!sums(after,h)||sums([...after,x],h)||k*x+y!==k*a+z)throw Error('anchor '+h+','+mask+','+x+','+k);
        grafts++;
      }
    }
  }
  // Every admissible subrow of a fixed finite piece of 2 mod h above 1 still admits 1.
  for(let mask=0;mask<(1<<10);mask++){
    const F=Array.from({length:10},(_,i)=>(i+2)*h+2).filter((_,i)=>mask>>i&1);
    if(sums(F,h)){if(!sums([...F,1],h))throw Error('coset obstruction');sharp++;}
  }
  return {h,admissible,grafts,sharpCosetRows:sharp};
}
const records=[2,3,4,5].map(test);
console.log(JSON.stringify(records));