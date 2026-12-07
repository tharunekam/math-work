export function unpackBouwkamp(code){
  const [order,width,height]=code.split(/\s+/).slice(0,3).map(Number);
  if(width!==height)throw Error("Expected squared square");
  const skyline=Array(width).fill(0),tiles=[];
  for(const m of code.matchAll(/\(([0-9,]+)\)/g)){
    const y=Math.min(...skyline);let x=skyline.indexOf(y);
    for(const k of m[1].split(",").map(Number)){
      if(x+k>width||y+k>height)throw Error("Invalid tile bounds");
      for(let j=x;j<x+k;j++){if(skyline[j]!==y)throw Error("Nonflat Bouwkamp segment");skyline[j]=y+k;}
      tiles.push([k,x,y,k,k]);x+=k;
    }
  }
  if(tiles.length!==order||skyline.some(y=>y!==height))throw Error("Incomplete Bouwkamp square");
  return [width,tiles];
}
