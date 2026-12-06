/** Expand every tile of one fixed physical source simultaneously.
 * A candidate for label k is either the tile k or any already derived
 * physical tiling of its k by k+1 frame. Labels can appear only once. */
export function fillSubtiles(labels,choices,accept){
  const rows=labels.map(k=>[k,choices[k]]).sort((a,b)=>a[1].length-b[1].length||a[0]-b[0]);
  const forced=Array(rows.length+1).fill(0n),parts=[];let tests=0;
  for(let j=rows.length-1;j>=0;j--){
    const candidates=rows[j][1];
    if(!candidates.length)return 0;
    let must=candidates[0];for(let id=1;id<candidates.length;id++)must&=candidates[id];
    if(must&forced[j+1])return 0;
    forced[j]=forced[j+1]|must;
  }
  function visit(j,used){if(j===rows.length){accept(used,parts);return;}
    const [k,opts]=rows[j],later=forced[j+1];
    for(const m of opts){tests++;if(m&(used|later))continue;
      parts.push([k,m]);visit(j+1,used|m);parts.pop();}
  }visit(0,0n);return tests;
}
export function maskLabels(mask){
  const labels=[];while(mask){const bit=mask&-mask;labels.push(bit.toString(2).length);mask^=bit;}return labels;
}
