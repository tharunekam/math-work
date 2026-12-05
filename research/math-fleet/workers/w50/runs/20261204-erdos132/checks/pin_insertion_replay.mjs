// Independent finite test of the insertion transfer on abstract edge colours.
// No geometry assumption; not a Lean proof.
function replay() {
  const rows=[];
  for (let n=2;n<=5;n++) {
    const edges=[];
    for(let i=0;i<n;i++) for(let j=i+1;j<n;j++) edges.push([i,j]);
    let total=0, maxLoss=0, tight=0;
    for(let word=0;word<3**edges.length;word++) {
      let t=word;
      const old=[0,0,0], added=[0,0,0];
      for(const [i,j] of edges) {
        const d=t%3;t=Math.floor(t/3);
        (j===n-1?added:old)[d]++;
      }
      let r0=0,r1=0,pin=0;
      for(let d=0;d<3;d++){
        const before=old[d]>0&&old[d]<=n-1;
        const after=old[d]+added[d]>0&&old[d]+added[d]<=n;
        r0+=Number(before);r1+=Number(after);pin+=Number(added[d]>0);
        if(before&&!after&&!added[d]) throw Error("unaffected rare colour lost");
      }
      if(r0>r1+pin) throw Error("rare loss bound");
      maxLoss=Math.max(maxLoss,r0-r1);tight+=Number(r0===r1+pin);total++;
    }
    rows.push({n,words:total,maxLoss,tight});
  }
  return rows;
}
console.log(JSON.stringify(replay(),null,2));
