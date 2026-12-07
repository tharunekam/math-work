/** Enumerate simple grid floorplans: no proper union of two or more
 * pieces is a rectangle. Simultaneous grid-line spacings may later vary. */
function simpleGrid(width,height,pieces) {
 const cells=width*height,full=(1n<<BigInt(cells))-1n,boxes=[],by=[];
 for(let y=0;y<height;y++)for(let x=0;x<width;x++){
  let options=[];for(let h=1;y+h<=height;h++)for(let w=1;x+w<=width;w++){
   let m=0n;for(let b=y;b<y+h;b++)for(let a=x;a<x+w;a++)m|=1n<<BigInt(b*width+a);
   options.push([x,y,w,h,m]);}by[y*width+x]=options;}
 const seen=new Set(),found=[];let complete=0;
 function normalize(bs){return bs.map(p=>p.slice(0,4).join(',')).sort().join(';');}
 function check(){
  complete++;let n=boxes.length;for(let mask=3;mask<(1<<n)-1;mask++)if(mask&(mask-1)){
   let x0=width,y0=height,x1=0,y1=0,area=0;
   for(let i=0;i<n;i++)if(mask>>i&1){const [x,y,w,h]=boxes[i];x0=Math.min(x0,x);y0=Math.min(y0,y);
     x1=Math.max(x1,x+w);y1=Math.max(y1,y+h);area+=w*h;}
   if(area===(x1-x0)*(y1-y0))return;}
  // Deduplicate geometries of a square grid under all eight dihedral maps.
  const reps=[];for(let swap=0;swap<=(width===height?1:0);swap++)for(let flipX=0;flipX<2;flipX++)
   for(let flipY=0;flipY<2;flipY++){const g=boxes.map(p=>{
    let [x,y,w,h]=p;if(swap)[x,y,w,h]=[y,x,h,w];
    return [flipX?width-x-w:x,flipY?height-y-h:y,w,h];});reps.push(normalize(g));}
  const k=reps.sort()[0];if(!seen.has(k)){seen.add(k);found.push(boxes.map(p=>p.slice(0,4)));}
 }
 function go(used){
  if(used===full){if(boxes.length===pieces)check();return;}
  if(boxes.length>=pieces)return;
  const empty=full^used,first=(empty&-empty).toString(2).length-1;
  for(const r of by[first])if(!(r[4]&used)){boxes.push(r);go(used|r[4]);boxes.pop();}
 }
 go(0n);return {width,height,pieces,complete,found};
}
export {simpleGrid};