function enumerateHistograms(){
  const answer=[];
  for(let n0=0;n0<=12;n0++)for(let n1=0;n1<=12-n0;n1++)for(let n2=0;n2<=12-n0-n1;n2++)
    for(let n3=0;n3<=12-n0-n1-n2;n3++)for(let n4=0;n4<=12-n0-n1-n2-n3;n4++){
      const n5=12-n0-n1-n2-n3-n4;
      if(n2+3*n3+6*n4+10*n5===90)answer.push([n0,n1,n2,n3,n4,n5]);
    }
  if(answer.length!==11)throw Error("histogram count");
  if(answer.some(h=>h[4]+6*h[2]<2*h[3]))throw Error("histogram scalar inequality");
  return {histograms:answer,minimum_five_rows:Math.min(...answer.map(h=>h[5])),arc_totals:[...new Set(answer.map(h=>h.reduce((sum,count,d)=>sum+d*count,0)))].sort((a,b)=>a-b)};
}
console.log(JSON.stringify(enumerateHistograms(),null,2));
