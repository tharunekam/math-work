// Every descendant replacing an oblong has the same total area. In addition,
// each viable resolution forces a set of final labels and a minimum number
// of final labels in each group. Two parents forcing the same final label
// cannot occur together in a distinct-inventory dissection.
export function geometricDescendantBounds(rules,allowed) {
  const maximum=Math.max(allowed.toString(2).length,...rules.map(r=>r[0]));
  const bits=Array.from({length:maximum+1},(_,k)=>k?1n<<BigInt(k-1):0n);
  const indices=new Map(bits.map((v,i)=>[v,i]));
  const groups=[()=>true,k=>k<=4,k=>k<=8,k=>k<=16,k=>k<=24,k=>k<=32,
    k=>k>16&&k<=32,k=>k>32&&k<=64,k=>k>64,k=>k%2===1,k=>k%3===1];
  const count=groups.map(()=>0);let area=0;
  for(let k=1;k<=maximum;k++)if(allowed&bits[k]){
    area+=k*(k+1);groups.forEach((group,i)=>{if(group(k))count[i]++;});
  }
  const forms=Array.from({length:maximum+1},()=>[]);
  for(const [k,h] of rules){
    const m=BigInt("0x"+h);
    if(!m||m>=bits[k])throw Error("Expected nonempty strictly descending rectangle rule");
    let cells=0;
    for(let t=m;t;){const bit=t&-t;t^=bit;const j=indices.get(bit);cells+=j*(j+1);}
    if(cells!==k*(k+1))throw Error("Rectangle replacement changes its area");
    forms[k].push([h,m]);
  }
  const lower=Array(maximum+1),retained=[];
  let eligible=0n;
  function collect(mask){
    if(mask&~eligible)return null;
    const min=groups.map(()=>0);let forced=0n,cells=0;
    for(let rest=mask;rest;){const bit=rest&-rest;rest^=bit;
      const d=lower[indices.get(bit)];
      cells+=d.area;
      if(cells>area||(forced&d.forced))return null;
      forced|=d.forced;
      for(let j=0;j<min.length;j++){min[j]+=d.min[j];if(min[j]>count[j])return null;}
    }
    return {forced,min,area:cells};
  }
  for(let k=1;k<=maximum;k++){
    if(k*(k+1)>area)continue;
    const candidates=[];
    if(allowed&bits[k])candidates.push({forced:bits[k],min:groups.map(f=>Number(f(k)))});
    for(const [h,m] of forms[k]){
      const d=collect(m);if(d){retained.push([k,h]);candidates.push(d);}
    }
    if(!candidates.length)continue;
    const d=candidates[0],minimum=d.min.slice();
    let forced=d.forced;
    for(const z of candidates.slice(1)){forced&=z.forced;for(let j=0;j<minimum.length;j++)minimum[j]=Math.min(minimum[j],z.min[j]);}
    lower[k]={forced,min:minimum,area:k*(k+1)};eligible|=bits[k];
  }
  return {eligible,retained,possible:m=>collect(m)!==null,area};
}
