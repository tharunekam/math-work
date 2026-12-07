export function leanData(r) {
  const list=a=>"["+a.map(x=>Array.isArray(x)?list(x):x).join(",")+"]";
  const cuts=q=>"["+q.map(([s,j])=>"."+s+(s==="zero"?"":" "+j)).join(",")+"]";
  if(r.siteID===-3)return ".center";
  if(r.siteID===-2)return ".unit";
  if(r.siteID===-1)return ".constant "+cuts(r.phase);
  if(r.siteID<0)throw Error("unsupported physical case");
  return ".fourth "+cuts(r.phase)+" "+r.siteID;
}
export function modulus(m) {
  const one=[1n],ph=new Map;
  for(let k=1;k<=m;k++)if(m%k===0){
    let a=Array(k+1).fill(0n);a[0]=-1n;a[k]=1n;
    for(const [j,h] of ph)if(k%j===0){const q=Array(a.length-h.length+1).fill(0n);for(let i=q.length-1;i>=0;i--){q[i]=a[i+h.length-1];for(let j=0;j<h.length;j++)a[i+j]-=q[i]*h[j];}if(a.some(x=>x!==0n))throw Error("cyclotomic division failed");a=q;}
    ph.set(k,a);
  }
  return ph.get(m).map(Number);
}
export function page(m,p,u,rows) {
  const mod=JSON.stringify(modulus(m)),i=m>>1;
  let src="import CompactSpokeCore\n\nnamespace Erdos132.CompactSpokePages\nopen CompactSpokeChart\nset_option maxRecDepth 500000\nset_option maxHeartbeats 0\n\n";
  for(const r of rows){
    const [i0,j,k]=r.anchor,name="r"+m+"_"+p+"_"+j+"_"+k+"_"+(r.siteID+4);
    if(i!==i0)throw Error("bad marked site");
    src+="def "+name+" : CompactSpokeChart.Claim := "+leanData(r)+"\n";
    src+="theorem "+name+"_checked : CompactSpokeChart.checkedClaim "+[m,p,u,mod,i,j,k,name].join(" ")+"=true := by decide +kernel\n";
  }
  src+="\nend Erdos132.CompactSpokePages\n";
  for(const r of rows){const [,j,k]=r.anchor;src+="#print axioms Erdos132.CompactSpokePages.r"+m+"_"+p+"_"+j+"_"+k+"_"+(r.siteID+4)+"_checked\n";}
  return src;
}
