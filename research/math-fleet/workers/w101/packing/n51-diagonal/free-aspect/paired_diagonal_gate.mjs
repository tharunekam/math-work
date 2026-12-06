// The two square-color characters are omega^(x+y) and omega^(x-y), with
// omega^3 = 1 and 1+omega+omega^2 = 0. A k by k+1 oblong contributes to
// these characters only for k = 1 mod 3. Its two contributions are each a
// negative third root, with exponents p,q satisfying q-p = y+2 (width is
// 1 mod 3) or q-p = y (width is 2 mod 3). A row projection fixes this
// difference without knowing any horizontal coordinate.
export function pairedDiagonalGate(side, labels) {
  if (!Number.isSafeInteger(side) || side < 1) throw Error("Expected a positive square side");
  const count = labels.filter(label => label % 3 === 1).length;
  const span = count + 1;
  const feasible = new Uint8Array(span ** 3);
  const index = (a,b,c) => (a*span+b)*span+c;

  // A zero character requires equal multiplicities. A character omega^p
  // requires one fewer copy of -omega^p than of each of the other roots.
  function margins(boardRoot) {
    if (boardRoot === null)
      return count%3 === 0 ? Array(3).fill(count/3) : null;
    if ((count+1)%3 !== 0) return null;
    const result = Array(3).fill((count+1)/3);
    result[boardRoot]--;
    return result.every(x => x >= 0) ? result : null;
  }
  const residue = side % 3;
  const rows = margins(residue === 0 ? null : residue === 1 ? 0 : 1);
  const columns = margins(residue === 0 ? null : 0);
  if (rows && columns) {
    // Enumerate the integer contingency tables for the plus and minus
    // exponents. Four entries determine all the other entries of a 3x3 table.
    for (let a=0; a<=Math.min(rows[0],columns[0]); a++)
      for (let b=0; b<=Math.min(rows[0]-a,columns[1]); b++) {
        const c=rows[0]-a-b;
        if (c>columns[2]) continue;
        for (let d=0; d<=Math.min(rows[1],columns[0]-a); d++)
          for (let e=0; e<=Math.min(rows[1]-d,columns[1]-b); e++) {
            const f=rows[1]-d-e, g=columns[0]-a-d, h=columns[1]-b-e;
            const i=columns[2]-c-f;
            if (i<0 || g+h+i!==rows[2]) continue;
            feasible[index(a+e+i,b+f+g,c+d+h)]=1;
          }
      }
    // A started tile has a fixed exponent difference. The unstarted tiles
    // may use any of the three differences. Compute the downward closure.
    for (let a=count;a>=0;a--) for(let b=count-a;b>=0;b--)
      for(let c=count-a-b;c>=0;c--) {
        const at=index(a,b,c);
        if (a+b+c<count)
          feasible[at] ||= feasible[at+span*span] || feasible[at+span] || feasible[at+1];
      }
  }
  return trace => {
    const used=[0,0,0];
    for(const [k,start,width] of trace)
      if(k % 3 === 1) used[(start + (width%3 === 1 ? 2 : 0))%3]++;
    return !!feasible[index(...used)];
  };
}
