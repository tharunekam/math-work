export const replay = function check(tiles,side) {
 const cells=new Uint8Array(side*side);
 if(new Set(tiles.map(x=>x[0])).size!==tiles.length)throw Error("Duplicate label");
 for(const [label,x,y,w,h] of tiles){
  if(![label,x,y,w,h].every(Number.isInteger)||label<=0||Math.min(w,h)!==label||Math.max(w,h)!==label+1||x<0||y<0||x+w>side||y+h>side)throw Error("Invalid tile");
  for(let row=y;row<y+h;row++)for(let col=x;col<x+w;col++){if(cells[row*side+col])throw Error("Overlap");cells[row*side+col]=1;}
 }
 if(cells.some(x=>x!==1))throw Error("Hole");
 return {side,labels:tiles.length,cells:cells.length};
};
