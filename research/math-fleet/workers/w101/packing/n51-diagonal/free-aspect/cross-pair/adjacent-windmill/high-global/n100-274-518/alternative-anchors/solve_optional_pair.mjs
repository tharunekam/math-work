/** Recover physical inventories for the easier hole and solve the other on
 * its exact complement. A partial primary search or a partial partner leaves
 * the whole pair open. Coordinates use the reported axis order for each hole. */
export function solveOptionalPair(entry, optionalHole, eventBox, {
  primaryLimit = 10000, partnerLimit = 50000, solutionLimit = 16
} = {}) {
  const {sizes, mask, hole, swap} = entry;
  const firstSize = sizes[hole], secondSize = sizes[1-hole].slice().sort((a,b)=>a-b);
  const all = BigInt('0x'+mask), partners=[];
  let witness = null;
  function validate(size, rows, expected) {
    const [width,height]=size, cells=new Uint8Array(width*height);
    let seen=0n, area=0;
    for (const [k,x,y,w,h] of rows) {
      if (![k,x,y,w,h].every(Number.isInteger) || k<1 || Math.min(w,h)!==k ||
          Math.max(w,h)!==k+1 || x<0 || y<0 || x+w>width || y+h>height) throw Error('invalid tile');
      const bit=1n<<BigInt(k-1);
      if (seen&bit) throw Error('duplicate label');
      seen|=bit; area+=w*h;
      for(let j=y;j<y+h;j++) for(let i=x;i<x+w;i++) {
        if(cells[j*width+i]++) throw Error('overlap');
      }
    }
    if(seen!==expected || area!==cells.length) throw Error('incomplete rectangle');
  }
  const firstAxes=firstSize.slice().sort((a,b)=>a-b);
  if(swap)firstAxes.reverse();
  const first=optionalHole(firstSize,secondSize,mask,{
    limit:primaryLimit,swapAxes:swap,solutionLimit,
    onPhysical(found) {
      const used=BigInt('0x'+found.mask);
      if((used&all)!==used)throw Error('inventory escaped');
      validate(firstAxes,found.tiles,used);
      const rem=all^used,word=rem.toString(16);
      let count=0; for(let m=rem;m;m&=m-1n) count++;
      let status,visits,answer;
      if(count<=26){
        const p=eventBox(...secondSize,word,partnerLimit);
        status=p.status;visits=p.visits;answer=p.solution;
      } else {
        const p=optionalHole(secondSize,[0,0],word,{limit:partnerLimit,onPhysical:()=>true});
        status=p.status;visits=p.nodes;answer=p.placements[0]?.tiles;
      }
      partners.push({firstMask:found.mask,firstCoordinates:found.tiles,remaining:word,count,status,visits});
      if(status!=='witness')return false;
      validate(secondSize,answer,rem);
      witness=[{size:firstAxes,tiles:found.tiles,mask:found.mask},{size:secondSize,tiles:answer,mask:word}];
      return true;
    }
  });
  const status=witness?'witness':first.status==='excluded' ||
    (first.status==='enumerated'&&partners.every(p=>p.status==='excluded'))?'excluded':'partial';
  const {placements,...primary}=first;
  return {status,primary,partners,...(witness?{witness}:{} )};
}
