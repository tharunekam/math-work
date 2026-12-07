/** Generate simple grid floorplans by rejecting a proper rectangular
 * subunion as soon as its last tile is placed. Only subunions involving
 * the new tile need to be checked. This works whether or not two interior
 * corners share a grid line. */
function incrementalSimpleGrid(width,height,pieces,{nodeLimit=Infinity,first=0,last=Infinity}={}) {
  const area=width*height,full=(1n<<BigInt(area))-1n,choices=[];
  for(let y=0;y<height;y++)for(let x=0;x<width;x++){
    const cs=[];for(let h=1;y+h<=height;h++)for(let w=1;x+w<=width;w++){
      let bits=0n;for(let t=y;t<y+h;t++)bits|=((1n<<BigInt(w))-1n)<<BigInt(t*width+x);
      cs.push([x,y,w,h,bits]);}choices.push(cs);}
  const boxes=[],found=new Map();let nodes=0,discarded=0,closed=0,capped=false,ordinal=0;
  function record(){closed++;const xs=[...new Set(boxes.flatMap(([x,y,w,h])=>[x,x+w]))].sort((a,b)=>a-b);
    const ys=[...new Set(boxes.flatMap(([x,y,w,h])=>[y,y+h]))].sort((a,b)=>a-b);
    const p=boxes.map(([x,y,w,h])=>[xs.indexOf(x),ys.indexOf(y),xs.indexOf(x+w)-xs.indexOf(x),ys.indexOf(y+h)-ys.indexOf(y)]);
    const reps=[];for(let swap=0;swap<2;swap++)for(let flip=0;flip<4;flip++){
      const u=(swap?ys:xs).length-1,v=(swap?xs:ys).length-1;
      const g=p.map(([x,y,w,h])=>{if(swap)[x,y,w,h]=[y,x,h,w];return [flip&1?u-x-w:x,flip&2?v-y-h:y,w,h];})
       .sort((a,b)=>a[1]-b[1]||a[0]-b[0]);reps.push(JSON.stringify([u,v,g]));}
    const key=reps.sort()[0];if(!found.has(key)){const [u,v,slots]=JSON.parse(key);found.set(key,{width:u,height:v,slots});}
  }
  function go(used,freeCells,subsets) {
    if(++nodes>nodeLimit){capped=true;return;}
    if(!freeCells){if(boxes.length===pieces)record();return;}
    const available=pieces-boxes.length;if(available<=0||freeCells<available)return;
    const free=full^used,cell=(free&-free).toString(2).length-1;
    for(const r of choices[cell]){
      if(!boxes.length){const i=ordinal++;if(i<first)continue;if(i>=last)break;}
      if(r[4]&used)continue;
      const [x,y,w,h]=r,size=w*h;if(freeCells-size<available-1)continue;
      const pending=[[x,y,x+w,y+h,size]];let valid=true;
      for(const [a,b,c,d,sum]of subsets){
        const ns=sum+size,nx=Math.min(a,x),ny=Math.min(b,y),ex=Math.max(c,x+w),ey=Math.max(d,y+h);
        if(ns===(ex-nx)*(ey-ny)&&ns!==area){valid=false;discarded++;break;}
        pending.push([nx,ny,ex,ey,ns]);}
      if(!valid)continue;boxes.push(r);go(used|r[4],freeCells-size,subsets.concat(pending));boxes.pop();if(capped)return;
    }
  }
  go(0n,area,[]);return {width,height,pieces,first,last:Number.isFinite(last)?last:null,next:ordinal-(capped?1:0),complete:!capped,nodes,discarded,closed,found:[...found.values()]};
}
export {incrementalSimpleGrid};