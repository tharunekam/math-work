/** Close a supplied collection of physical rectangles under horizontal or
 * vertical cuts. A rectangle may be rotated. Each pair of input label sets
 * must be disjoint. Parent records refer only to earlier records. */
function slicingPanels(input, cap, budget=100000) {
  const rows=[], masks=[], edgeIndex=new Map(), keys=new Set();
  let examined=0, compatible=0, complete=true;
  function insert(u,v,m,origin) {
    const k=u+'/'+v+'/'+m;
    if(keys.has(k))return;
    if(rows.length>=budget){complete=false;return;}
    keys.add(k);rows.push([u,v,m,origin]);masks.push(BigInt('0x'+m));
  }
  for(const row of input){if(row[0]<=cap&&row[1]<=cap)insert(...row);}
  const initial=rows.length;
  for(let current=0;current<rows.length&&complete;current++){
    const [u,v]=rows[current], mc=masks[current];
    // (height,width) lists all distinct orientations of the new panel.
    const orientations=u===v?[[u,v]]:[[u,v],[v,u]];
    for(const [height,width] of orientations){
      const earlier=edgeIndex.get(height)||[];
      for(const [id,otherWidth] of earlier){
        if(width+otherWidth>cap)continue;
        examined++;
        if(mc&masks[id])continue;
        compatible++;
        const combinedWidth=width+otherWidth;
        insert(Math.min(height,combinedWidth),Math.max(height,combinedWidth),
          (mc|masks[id]).toString(16),['slice',id,current,height,otherWidth,width]);
        if(!complete)break;
      }
      if(!complete)break;
    }
    for(const [height,width] of orientations){
      if(!edgeIndex.has(height))edgeIndex.set(height,[]);
      edgeIndex.get(height).push([current,width]);
    }
  }
  return {rows,initial,complete,examined,compatible};
}
export {slicingPanels};