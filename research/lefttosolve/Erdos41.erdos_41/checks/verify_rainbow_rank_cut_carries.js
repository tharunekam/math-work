"use strict";
function audit(){
  const row=[0,4,7,27,32,93,137,212,355,500,667,1121,1810,3154,3692,4562,6087,8011,8822,10131,12766,14400,16604,18011,21530];
  const marking=[0,0,0,0,1,0,1,0,0,2,1,1,2,1,3,2,3,1,2,2,2,3,3,3,3];
  function run(a) {
    const n=a.length,colors=Array.from({length:4},()=>[]);
    for(let i=0;i<n;i++)colors[marking[i]].push(i);
    const seen=new Set();
    for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){
      const s=a[i]+a[j]+a[k];if(seen.has(s))throw Error('triple collision');seen.add(s);
    }
    const buckets=new Map(),eq=[];
    for(const i of colors[0])for(const j of colors[1])for(const k of colors[2])for(const l of colors[3]){
      const v=[i,j,k,l],s=v.reduce((z,t)=>z+a[t],0);
      const old=buckets.get(s)||[];
      for(const w of old){
        const pts=v.concat(w);if(new Set(pts).size!==8)throw Error('shared site');
        eq.push({v,w,mask:pts.reduce((m,t)=>m|(1<<t),0)});
      }
      old.push(v);buckets.set(s,old);
    }
    function capacity(eqs) {
      if(!eqs.length)return 0;
      let best=1;
      for(let i=0;i<eqs.length;i++)for(let j=i+1;j<eqs.length;j++){
        if(eqs[i]&eqs[j])continue;
        best=2;const both=eqs[i]|eqs[j];
        for(let k=j+1;k<eqs.length;k++)if(!(both&eqs[k]))return 3;
      }
      return best;
    }
    const byCut=[],example=[];
    const L=1+a.at(-1);
    for(let cut=0;cut<n;cut++){
      const t=a[cut]+L,nonzero=[];
      for(const e of eq){
        const delta=e.v.reduce((v,j)=>v+Number(j>=cut),0)-e.w.reduce((v,j)=>v+Number(j>=cut),0);
        const other=e.v.reduce((v,j)=>v+Math.floor((a[j]+L)/t),0)-e.w.reduce((v,j)=>v+Math.floor((a[j]+L)/t),0);
        if(delta!==other||Math.abs(delta)>3)throw Error('ordinary carry mismatch');
        if(delta){nonzero.push(e.mask);if(!example.length)example.push({rank:cut+1,radix:t,left:e.v.map(j=>a[j]+L),right:e.w.map(j=>a[j]+L),carry:delta})}
      }
      byCut.push({rank:cut+1,nonzero:nonzero.length,matching:capacity(nonzero)});
    }
    return {sites:n,unordered_triples:seen.size,rainbow_pairs:eq.length,matching_by_rank:byCut.map(z=>z.matching),nonzero_by_rank:byCut.map(z=>z.nonzero),first_witness:example[0]};
  }
  const separated=row.map((x,i)=>i<12?x:x+5*row.at(-1)+1);
  const first=run(row),next=run(separated);
  if(next.matching_by_rank[12]!==0)throw Error('macroscopic separator');
  return {marking,original:first,translated_upper_half:next,zero_separator_rank:13};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
