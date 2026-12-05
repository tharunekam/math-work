// Width K, first four sites in little-endian order. Scans the full viability graph.
function verify(width, robust) {
  const cycle = [14, 3, 13, 5, 12, 7, 9];
  const tails = 2 ** (width-4), total = 7*tails;
  const mask = 2**width-1, high = 2**(width-1);
  let alive = new Uint8Array(total).fill(1), next = new Uint8Array(total);
  for (let iteration=1;;iteration++) {
    let survivors=0, changes=0;
    for (let phase=0;phase<7;phase++) {
      const following=(phase+1)%7;
      const left=(cycle[following]&1)^Number((cycle[phase]&3)!==0);
      for (let tail=0;tail<tails;tail++) {
        const i=phase*tails+tail, state=(tail<<4)|cycle[phase];
        const ordinary=(((state<<1)|left)^(state|(state>>>1)))&mask;
        const other=ordinary^((state&high)?0:high);
        const a=alive[following*tails+(ordinary>>>4)];
        const b=alive[following*tails+(other>>>4)];
        next[i]=Number((ordinary&15)===cycle[following] && (robust?(a&&b):(a||b)));
        survivors+=next[i];
        changes+=Number(next[i]!==alive[i]);
      }
    }
    [alive,next]=[next,alive];
    if(!survivors||!changes) return {width,robust,states:total,survivors,iteration};
  }
}
const maximum=Number(process.argv[2]||22);
if(!Number.isInteger(maximum)||maximum<8||maximum>24)throw Error("expected maximum width 8 through 24");
for(let width=8;width<=maximum;width++)for(const robust of [false,true])
  console.log(JSON.stringify(verify(width,robust)));
