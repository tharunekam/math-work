export function exactRectangleReference(labels,width,height,limit=100000) {
  const cells=new Uint8Array(width*height),placed=[],used=labels.map(()=>false);let visits=0,interrupted=false;
  function go(){
    if(++visits>limit){interrupted=true;return false;}
    const p=cells.indexOf(0);if(p<0)return used.every(Boolean);
    const x=p%width,y=Math.floor(p/width);
    for(let i=labels.length-1;i>=0;i--)if(!used[i])for(let r=0;r<2;r++){
      const k=labels[i],w=k+r,h=k+1-r;if(x+w>width||y+h>height)continue;
      let ok=true;
      for(let v=y;v<y+h&&ok;v++)for(let u=x;u<x+w;u++)if(cells[v*width+u]){ok=false;break;}
      if(!ok)continue;
      for(let v=y;v<y+h;v++)cells.fill(1,v*width+x,v*width+x+w);
      used[i]=true;placed.push([k,x,y,w,h]);if(go())return true;
      used[i]=false;placed.pop();for(let v=y;v<y+h;v++)cells.fill(0,v*width+x,v*width+x+w);
      if(interrupted)return false;
    }
    return false;
  }
  const found=go();return {status:found?"packing":interrupted?"partial":"exhausted",visits,tiles:found?placed.slice():null};
}
