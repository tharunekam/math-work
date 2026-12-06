/** A raw k by k+1 tile can survive as k, or be replaced with all children
 * of a recorded physical dissection. This computes an upper bound: different
 * parent subtrees may reuse the same final label. If a parent is absent even
 * from this bound, it cannot occur in a genuine inventory with distinct leaves.
 * Every child in recorded proper dissections is strictly smaller than its
 * parent. One ascent by parent index therefore closes all finite derivations. */
export function possibleAncestors(raw, rules) {
  const sorted=rules.slice().sort((a,b)=>a[0]-b[0]);
  let allowed=BigInt('0x'+raw);const additions=[];
  for(const [parent,word,...origin] of sorted){
    const children=BigInt('0x'+word),bit=1n<<BigInt(parent-1);
    if(children===0n||children>=bit)throw Error('nondecreasing replacement rule');
    if(!(allowed&bit)&&(children&allowed)===children){
      allowed|=bit;additions.push([parent,word,...origin]);
    }
  }
  return {allowed:allowed.toString(16),additions};
}
