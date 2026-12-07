"use strict";
function audit(){
  const h=3,k=2,s=3,B=32n;
  let e=0n;function atom(){return B**(e++)}
  const offsets=Array.from({length:s},atom),cells=Array.from({length:k},()=>[]);
  for(let j=0;j<k;j++)for(let t=0;t<s;t++)cells[j].push([atom(),atom()]);
  const z=Array.from({length:k},atom),O=Array.from({length:k},atom),L=atom();
  const driver=offsets.map(a=>L+a),old=[],idx=new Map(),shells=[];
  for(let j=0;j<k;j++){
    const colors=[[],[],[]];
    for(let t=0;t<s;t++){const [u,v]=cells[j][t];
      const values=[O[j]+u,O[j]+v,O[j]+z[j]-offsets[t]-u-v];
      values.forEach((x,i)=>{idx.set(x,old.length);old.push(x);colors[i].push(x)});
    }shells.push(colors);
  }
  const sites=old.concat(driver),sum3=new Set();
  for(let a=0;a<sites.length;a++)for(let b=a;b<sites.length;b++)for(let c=b;c<sites.length;c++){
    const S=sites[a]+sites[b]+sites[c];if(sum3.has(S))throw Error("not ordinary B3");sum3.add(S)
  }
  const entries=shells.map((colors,j)=>{
    const at=new Map(),special=L+3n*O[j]+z[j];let n=0;
    for(const x of colors[0])for(const y of colors[1])for(const z of colors[2]){
      n++;
      for(let i=0;i<s;i++){
        const center=x+y+z+driver[i],a=at.get(center)||new Map();
        if(a.has(i))throw Error("ambiguous anchor triple");
        const mask=[x,y,z].reduce((u,t)=>u|(1<<idx.get(t)),0);a.set(i,mask);at.set(center,a)
      }
    }
    for(const a of at.values()){let occupied=0;for(const m of a.values()){if(m&occupied)throw Error("overlapping old anchors");occupied|=m}}
    return {n,at,special}
  });
  let total=0,max=0;
  for(const a of entries[0].at.values())for(const b of entries[1].at.values()){
    let q=0;for(const t of a.keys())if(b.has(t))q++;total+=q;max=Math.max(max,q)
  }
  if(total!==s*entries[0].n*entries[1].n||max!==s)throw Error("centre double count");
  const masks=driver.map((_,i)=>entries[0].at.get(entries[0].special).get(i)|entries[1].at.get(entries[1].special).get(i));
  const hist=Array(s+1).fill(0);
  for(let retained=0;retained<1<<old.length;retained++)hist[masks.filter(m=>(retained&m)===m).length]++;
  const expected=[63**3,3*63**2,3*63,1];
  if(hist.some((n,i)=>n!==expected[i]))throw Error("exact independent site survival");
  return {order:h,old_shells:k,drivers:s,all_sites:sites.length,unique_unordered_triples:sum3.size,
    centers_per_shell:entries.map(e=>e.at.size),common_driver_count_over_all_center_pairs:total,
    max_common_stencil:max,number_of_site_thinnings:1<<old.length,retained_driver_histogram:hist,
    rational_survival_per_driver:"1/64",all_centerwise_old_supports_disjoint:true};
}
if(typeof module!=="undefined"&&require.main===module)console.log(JSON.stringify(audit(),null,2));
