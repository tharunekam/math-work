/** Compare the emitted physical rule table with the original 29-difference availability predicate.
 * Usage: bench(positiveBDD, emittedRows, leftWords, alsoDirect). */
export function bench(table,rows,lefts,alsoDirect=true) {
  const compiled=rows.map(group=>group.map(([l,r,a,d])=>[BigInt(l),BigInt(r),a,d]));
  function direct(on,j){
    const i=45+j;
    for(let d=1;d<=29;d++){
      for(let slot=0;slot<4;slot++){
        const start=i-d*slot;if(start<0||start+3*d>=90)continue;
        let found=true;
        for(let z=0;z<4;z++)if(z!==slot&&!(on&(1n<<BigInt(start+z*d)))){found=false;break;}
        if(found)return false;
      }
    }
    return true;
  }
  function run(kind){
    let nodes=0,incidences=0,rejected=0,checksum=0;
    const accepted=[]; const t=Date.now();
    for(const left of lefts){
      const l=BigInt(left),active=compiled.map(group=>group.filter(r=>(r[0]&l)===r[0]).map(r=>r[1]));
      function visit(id,j,word,near){
        nodes++;if(j<0){if(id!==1)throw Error('invalid terminal');incidences++;checksum=(checksum+near)>>>0;accepted.push(left,near);return;}
        let no=id,yes=id;
        if(id>1){const row=table.encoded[id-2];if(row%32===j){const pair=Math.floor(row/32);no=Math.floor(pair/32768);yes=pair%32768;}}
        if(no)visit(no,j-1,word,near);
        if(yes){
          const allowed=kind==='precomputed'?active[j].every(m=>(m&word)!==m):direct(word|l,j);
          if(allowed)visit(yes,j-1,word|1n<<BigInt(45+j),near+2**j);else rejected++;
        }
      }
      visit(table.root,21,0n,0);
    }
    return {accepted,words:lefts.length,nodes,incidences,rejected,checksum,seconds:(Date.now()-t)/1000};
  }
  const precomputed=run('precomputed'),physical=alsoDirect?run('direct'):null;
  if(physical)for(const k of ['words','nodes','incidences','rejected','checksum'])if(precomputed[k]!==physical[k])throw Error('mismatch '+k);
  if(physical&&(precomputed.accepted.length!==physical.accepted.length||
      precomputed.accepted.some((x,i)=>x!==physical.accepted[i])))throw Error('mismatched positive pairs');
  delete precomputed.accepted;if(physical)delete physical.accepted;
  return {precomputed,physical};
}
