function checkPrices(){
  const d=120;let tested=0,equal=0;for(let x=0;4*x<=3*d;x++)for(let y=0;4*y<=3*d;y++){
    if(4*x*y>d*d)continue;const gap=7*d*d-9*d*(x+y)+11*x*y;
    if(gap<0)throw Error("singleton price");tested++;if(!gap)equal++;
  }
  return{gridDenominator:d,pricedPairs:tested,tightPairs:equal};
}
console.log(JSON.stringify(checkPrices(),null,2));
