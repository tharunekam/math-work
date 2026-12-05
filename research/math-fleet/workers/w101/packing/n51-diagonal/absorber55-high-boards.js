#!/usr/bin/env node
// Use the published 55-by-56 dissection by the consecutive labels 1 through 20.
// Replace one 55 in a catalogued square board with that dissection, then choose
// disjoint unchanged catalogued boards. A second actual 55 remains available.
// Exact residual square area is necessary only. This does not test placement.
"use strict";
const high=require("./high-minimum-signed-catalog.json");
function scan(highBoards,macro,cutoff) {
  const bit=k=>1n<<BigInt(k-1);
  const prefix=n=>(1n<<BigInt(n))-1n;
  const boards=highBoards.map(([side,mask])=>({side,mask:BigInt("0x"+mask)}));
  const macroBit=bit(macro);
  const maximum=256;
  const hits=[];
  let anchors=0,disjointFamilies=0,exactCovers=0;
  for(let anchor=0;anchor<boards.length;anchor++) {
    const first=boards[anchor];
    if(!(first.mask&macroBit))continue;
    anchors++;
    function visit(start,covered,area,picked) {
      disjointFamilies++;
      const largest=covered.toString(2).length;
      for(let n=largest;n<=maximum;n++) {
        const residualArea=n*(n+1)*(n+2)/3-area;
        if(residualArea<0)continue;
        const side=Math.floor(Math.sqrt(residualArea));
        if(side*side!==residualArea)continue;
        if(!residualArea) {
          if(covered===prefix(n)&&picked.length>=2)exactCovers++;
          continue;
        }
        const residual=prefix(n)^covered;
        if(residual.toString(2).length+1>side)continue;
        const labels=[];
        for(let k=cutoff+1;k<=n;k++)if(residual&bit(k))labels.push(k);
        hits.push({n,side,picked,remainingLabels:labels.length});
      }
      for(let k=start;k<boards.length;k++) {
        if(k===anchor||(covered&boards[k].mask))continue;
        visit(k+1,covered|boards[k].mask,area+boards[k].side**2,[...picked,k]);
      }
    }
    visit(0,(first.mask^macroBit)|prefix(cutoff),first.side**2,[anchor]);
  }
  return {anchors,disjointFamilies,exactCovers,oneAdditionalSquareArea:hits};
}
console.log(JSON.stringify(scan(high.atLeast21,55,20),null,2));
