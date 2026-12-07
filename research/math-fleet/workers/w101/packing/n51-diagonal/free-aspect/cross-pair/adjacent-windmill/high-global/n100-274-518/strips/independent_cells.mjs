export function bruteBands(width,height,labels) {
 const cells=new Uint8Array(width*height),masks=new Set();let nodes=0;
 function place(used){nodes++;let square=cells.indexOf(0);if(square<0){masks.add(used.toString(16));return;}
 let x=square%width,y=Math.floor(square/width);for(let k of labels){let id=1n<<BigInt(k-1);if(used&id)continue;
 for(let h=k;h<=k+1;h++){let w=2*k+1-h;if(y+h>height||x+w>width)continue;
 let empty=true;for(let j=y;j<y+h&&empty;j++)for(let i=x;i<x+w;i++)if(cells[j*width+i]){empty=false;break;}
 if(!empty)continue;for(let j=y;j<y+h;j++)cells.fill(1,j*width+x,j*width+x+w);
 place(used|id);for(let j=y;j<y+h;j++)cells.fill(0,j*width+x,j*width+x+w);
 }}}
 place(0n);return {masks:[...masks].sort(),nodes};
}
