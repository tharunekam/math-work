export function roundEvenBoard(rectangles,width,height,up) {
 if(width%2||height%2)throw Error("both outer dimensions must be even");
 function cover(rows,W,H){
  const cells=new Uint8Array(W*H);
  for(const [name,x,y,w,h]of rows){
   if(![x,y,w,h].every(Number.isInteger)||x<0||y<0||w<0||h<=0||x+w>W||y+h>H)throw Error("bounds on "+name);
   for(let j=y;j<y+h;j++)for(let i=x;i<x+w;i++)if(cells[j*W+i]++)throw Error("overlap at "+[i,j]);
  }
  if(cells.some(c=>c!==1))throw Error("missing cells");
 }
 cover(rectangles,width,height);
 if(rectangles.some(([,x,y,w,h])=>(y%2||h%2)))throw Error("transverse bands must have even endpoints");
 const h=x=>Math.floor((x+(up?1:0))/2);
 const compressed=rectangles.map(([k,x,y,w,H])=>[k,h(x),y/2,h(x+w)-h(x),H/2]);
 cover(compressed,width/2,height/2);
 return compressed;
}
