export function fillCornerVacancies(board, side, release, missing, budget) {
  const full = (1n << BigInt(side)) - 1n;
  const free = Array(side).fill(full);
  const fixed = [], pool = missing.slice(), placed = [];
  const tileBits = new Map();
  function span(w,x) {
    if(!tileBits.has(w)) tileBits.set(w, Array.from({length: side - w + 1}, (_, i) => ((1n << BigInt(w))-1n) << BigInt(i)));
    return tileBits.get(w)[x];
  }
  for (const [i,r] of board.entries()) {
    if (release & (1 << i)) { pool.push(r[0]); continue; }
    const [,x,y,w,h] = r, bits = span(w,x);
    for (let v=y; v<y+h; v++) free[v] &= ~bits;
    fixed.push(r);
  }
  let visits=0, capped=false, solution=null;
  function search(labels) {
    if (!labels.length) {
      if (free.some(bits=>bits!==0n)) throw Error("Incomplete tiling");
      solution = [...fixed,...placed]; return true;
    }
    if (++visits > budget) { capped=true; return false; }
    let best = null;
    function consider(bits, y, atRight, atTop) {
      while(bits) {
        const bit = bits & -bits, x = bit.toString(2).length-1; bits ^= bit;
        const moves = [];
        for (const [i,k] of labels.entries()) for (let rot=0;rot<2;rot++) {
          const w=k+rot,h=k+1-rot,ox=atRight?x-w+1:x,oy=atTop?y-h+1:y;
          if(ox<0||oy<0||ox+w>side||oy+h>side)continue;
          const strip=span(w,ox);let clear=true;
          for(let v=oy;v<oy+h;v++) if ((free[v]&strip)!==strip) {clear=false;break;}
          if(clear)moves.push([i,[k,ox,oy,w,h],strip]);
          if(best&&moves.length>=best.length)break;
        }
        if(!moves.length)return false;
        if(!best||moves.length<best.length)best=moves;
      }
      return true;
    }
    for(let y=0;y<side;y++) {
      const row=free[y];if(!row)continue;
      const bottom=row&~(free[y-1]??0n),top=row&~(free[y+1]??0n);
      if(!(bottom|top))continue;
      const l=~(row<<1n),r=~(row>>1n);
      if(!consider(bottom&l,y,false,false)||!consider(bottom&r,y,true,false)||
         !consider(top&l,y,false,true)||!consider(top&r,y,true,true))return false;
    }
    if(!best)throw Error("Nonempty finite free region has no corners");
    for(const [i,r,strip] of best) {
      const [,x,y,w,h]=r;
      for(let v=y;v<y+h;v++) free[v]^=strip;placed.push(r);
      if(search(labels.filter((_,j)=>j!==i)))return true;
      placed.pop();for(let v=y;v<y+h;v++)free[v]^=strip;
      if(capped)return false;
    }
    return false;
  }
  search(pool.sort((a,b)=>b-a));return{visits,capped,solution};
}
