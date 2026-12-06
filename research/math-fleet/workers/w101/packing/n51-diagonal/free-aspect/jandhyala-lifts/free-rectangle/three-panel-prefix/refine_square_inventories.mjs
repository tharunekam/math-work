/** Replace one k by an independently constructed k by k+1 rectangle.
 * The board keeps its side. A second catalogue square must occupy the complement. */
export function oneSubstitution(n, left, right, squares, rules) {
  const full=(1n<<BigInt(n))-1n, grouped=new Map(), output=[];
  for(const [parent, leaves] of rules) {
    const bit=1n<<BigInt(parent-1);
    const inRange=leaves.map(h=>BigInt('0x'+h)).filter(m=>m<=full&&m!==bit);
    if(inRange.length) grouped.set(parent,inRange);
  }
  const partner=new Set(squares.get(right).filter(h=>BigInt('0x'+h)<=full));
  const counts={physical_roots:0, eligible_parents:0, fitting_substitutions:0, matching_partners:0};
  if(!partner.size) return {n,left,right,partner_count:0,counts,output};
  for(const hex of squares.get(left)) {
    const m=BigInt('0x'+hex), outside=m&~full;
    if(outside&&(outside&(outside-1n))) continue;
    counts.physical_roots++;
    for(let bits=outside||m;bits;bits&=bits-1n) {
      const unit=bits&-bits, parent=unit.toString(2).length, options=grouped.get(parent);
      if(!options) continue;
      counts.eligible_parents++;
      const fixed=m^unit;
      for(const leaves of options) {
        if(fixed&leaves) continue;
        counts.fitting_substitutions++;
        const complement=(full^(fixed|leaves)).toString(16);
        if(partner.has(complement)) {
          counts.matching_partners++;
          output.push({root:hex,parent,leaves:leaves.toString(16),complement});
        }
      }
    }
  }
  return {n,left,right,partner_count:partner.size,counts,output};
}

/** Each virtual oblong in a physical square can independently keep its label
 * or use a catalogue dissection of the same dimensions. Results are unions of
 * pairwise disjoint raw labels. Different choices for the same label in
 * different boards are allowed. */
export function refineSquares(roots,n,oblongs,budget=Infinity,startRoot=0) {
  const full=(1n<<BigInt(n))-1n, alternatives=new Map(), outputs=new Map();
  for (const [k,rows] of oblongs) {
    const choices=new Set(rows.map(h=>BigInt("0x"+h)).filter(m=>m>0n&&m<=full));
    if(k<=n) choices.add(1n<<BigInt(k-1));
    alternatives.set(k,[...choices]);
  }
  for(let k=1;k<=n;k++) if(!alternatives.has(k)) alternatives.set(k,[1n<<BigInt(k-1)]);
  let visits=0, possible=0, pruned=0, assignments=0, done=startRoot;
  for(let root=startRoot;root<roots.length;root++) {
    if(visits>=budget)break;
    const h=roots[root], domains=[];
    let impossible=false, forced=0n;
    for(let m=BigInt("0x"+h);m;m&=m-1n) {
      const k=(m&-m).toString(2).length, variants=alternatives.get(k);
      if(!variants?.length){impossible=true;break;}
      let must=variants[0]; for(let j=1;must&&j<variants.length;j++)must&=variants[j];
      if(must&forced){impossible=true;break;}
      domains.push({k,variants,must}); forced|=must;
    }
    if(impossible){done=root+1;continue;}
    for(const d of domains) {
      const others=forced^d.must;
      d.rows=d.variants.filter(m=>!(m&others));
      if(!d.rows.length){impossible=true;break;}
    }
    if(impossible){done=root+1;continue;}
    possible++;
    domains.sort((a,b)=>a.rows.length-b.rows.length);
    const choices=[],seen=domains.map(()=>new Set());
    function visit(i,used){
      visits++;
      if(visits>budget)return false;
      if(i===domains.length){
        assignments++;
        if(!outputs.has(used)) outputs.set(used,[h,choices.slice()]);
        return true;
      }
      if(seen[i].has(used)){pruned++;return true;}
      for(const variant of domains[i].rows){
        if(used&variant)continue;
        const k=domains[i].k, added=variant!==(1n<<BigInt(k-1));
        if(added)choices.push([k,variant.toString(16)]);
        if(!visit(i+1,used|variant))return false;
        if(added)choices.pop();
      }
      seen[i].add(used);return true;
    }
    if(!visit(0,0n))break;
    done=root+1;
  }
  return {outputs,stats:{n,startRoot,done,total:roots.length,visits,possible,pruned,assignments,unique:outputs.size,finished:done===roots.length}};
}
