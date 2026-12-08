function checkLiftedOriginalBiaffineRectangles(){
  let cases=0, positive=0, triedCells=0, uniqueAmbientSites=0, checkedMarks=0, nontrivial=0, crossed=0;
  for(const P of [31,47,61,79,97,127,193,257,509])for(let K=1;K<=5;K++)for(let d=1;d<=4;d++){
    const W=Math.floor((P-1)/6)+1,H=W+3, maxBlocks=Math.floor(P/K);
    if(d*K>H)continue;
    const hlen=b=>b===maxBlocks-1?K+P%K:K;
    const R=d*(K-1+P%K);
    const horiz=[];
    for(let b=0;b<maxBlocks;b++){const block=Array.from({length:hlen(b)},(_,j)=>d*(b*K+j)%P);horiz.push(block);
      if(block.some((x,j)=>j>0&&x<block[j-1]))crossed++;}
    if(new Set(horiz.flat()).size!==P||horiz.flat().length!==P)throw Error('horizontal enumeration');
    const vertical=[];
    for(let e=0;e<d;e++){
      const strip=[];for(let y=e;y<H;y+=d)strip.push(y);
      const v=Math.floor(strip.length/K);
      for(let c=0;c<v;c++)vertical.push(strip.slice(c*K,c+1===v?Infinity:(c+1)*K));
    }
    if(new Set(vertical.flat()).size!==H||vertical.flat().length!==H)throw Error('height enumeration');
    for(let seed=0;seed<4;seed++){
      cases++;let total=0;
      const member=(x,y)=>x<W&&R<=x&&x+R<W&&((13*x*x+17*y*y+19*x*y+seed*7+5)%23<(8+seed));
      for(let x=0;x<W;x++)for(let y=0;y<H;y++)if(member(x,y))total++;
      if(!total)continue;
      positive++;uniqueAmbientSites+=P*H;
      let best=null;
      for(const bx of horiz)for(const vy of vertical){triedCells++;let marks=[];
        for(let j=0;j<bx.length;j++)for(let k=0;k<vy.length;k++)if(member(bx[j],vy[k]))marks.push([j,k]);
        if(!best||marks.length*best.volume>best.marks.length*bx.length*vy.length)best={bx,vy,marks,volume:bx.length*vy.length};
      }
      const {bx,vy,marks,volume}=best;if(!marks.length||marks.length*P*H<total*volume)throw Error('positive density');
      if(!(K<=bx.length&&bx.length<2*K&&K<=vy.length&&vy.length<2*K))throw Error('side lengths');
      const [j0,k0]=marks[0],x0=bx[j0]-j0*d,y0=vy[k0]-k0*d;
      if(x0<0||x0+(bx.length-1)*d>=W||y0<0||y0+(vy.length-1)*d>=H)throw Error('whole box lift');
      if(!bx.every((x,j)=>x===x0+j*d)||!vy.every((y,k)=>y===y0+k*d))throw Error('true common stride');
      if(d>1)nontrivial++;
      for(const [j,k] of marks){checkedMarks++;if(!member(x0+j*d,y0+k*d))throw Error('original mark');}
    }
  }
  return {cases,positive,triedCells,uniqueAmbientSites,checkedMarks,nontrivial,crossed};
}

console.log(JSON.stringify(checkLiftedOriginalBiaffineRectangles()));
