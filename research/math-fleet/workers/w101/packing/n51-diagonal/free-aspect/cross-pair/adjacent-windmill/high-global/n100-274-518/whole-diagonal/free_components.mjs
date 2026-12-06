/** Necessary geometric checks for physical placements in a square.
 * Coordinate compression preserves edge-connected open cells. Histograms
 * over each horizontal slab enumerate every maximal empty rectangle.
 * Each unplaced tile must fit into one free component; uniquely eligible
 * tiles are forced there, and its other area must be a subset sum. */
function freeComponentGate(side,boxes) {
  const tileBits=boxes.map((_,i)=>1n<<BigInt(i));
  function subset(target,weights) {
    if(target<0)return false;if(!target)return true;
    let total=weights.reduce((s,a)=>s+a,0);if(total<target)return false;
    target=Math.min(target,total-target);if(!target)return true;
    let gcd=0;for(let a of weights){let b=gcd;while(b)[a,b]=[b,a%b];gcd=a;}
    if(target%gcd)return false;target/=gcd;
    const end=1n<<BigInt(target),limit=2n*end-1n;let sums=1n;
    for(const w of weights)if(w/gcd<=target){sums=(sums|(sums<<BigInt(w/gcd)))&limit;if(sums&end)return true;}
    return false;
  }
  return (mask,placed)=>{
    if(!placed.length)return true;
    const X=new Set([0,side]),Y=new Set([0,side]);
    for(const [,x,y,w,h] of placed){X.add(x);X.add(x+w);Y.add(y);Y.add(y+h);}
    const xs=[...X].sort((a,b)=>a-b),ys=[...Y].sort((a,b)=>a-b),nx=xs.length-1,ny=ys.length-1;
    const xi=new Map(xs.map((x,i)=>[x,i])),yi=new Map(ys.map((y,i)=>[y,i]));
    const grid=new Int16Array(nx*ny);
    for(const [,x,y,w,h]of placed){const end=yi.get(y+h);for(let j=yi.get(y);j<end;j++)
      grid.fill(-1,j*nx+xi.get(x),j*nx+xi.get(x+w));}
    const components=[null],queue=new Int32Array(grid.length);
    for(let k=0;k<grid.length;k++)if(!grid[k]){
      const id=components.length,c={area:0,charge:0,best:new Uint16Array(side+1),optional:[],forced:0,odd:0};
      components.push(c);let head=0,tail=1;queue[0]=k;grid[k]=id;
      while(head<tail){const q=queue[head++],x=q%nx,y=(q-x)/nx,dx=xs[x+1]-xs[x],dy=ys[y+1]-ys[y];
        c.area+=dx*dy;if((dx&dy&1)!==0)c.charge+=((xs[x]+ys[y])%2)?-1:1;
        const insert=(v)=>{if(!grid[v]){grid[v]=id;queue[tail++]=v;}};
        if(x)insert(q-1);if(x+1<nx)insert(q+1);if(y)insert(q-nx);if(y+1<ny)insert(q+nx);
      }
    }
    const heights=new Uint16Array(nx),stack=[];
    for(let y=0;y<ny;y++){
      for(let x=0;x<nx;x++)heights[x]=grid[y*nx+x]>0?heights[x]+ys[y+1]-ys[y]:0;
      stack.length=0;
      for(let x=0;x<=nx;x++){
        const height=x===nx?0:heights[x];let start=x;
        while(stack.length&&stack[stack.length-1][1]>height){
          const [a,h]=stack.pop(),w=xs[x]-xs[a],lo=Math.min(h,w),hi=Math.max(h,w);
          const c=components[grid[y*nx+a]];if(c.best[lo]<hi)c.best[lo]=hi;start=a;
        }
        if(height&&(!stack.length||stack[stack.length-1][1]<height))stack.push([start,height]);
      }
    }
    for(const c of components.slice(1))for(let k=side-1;k>0;k--)c.best[k]=Math.max(c.best[k],c.best[k+1]);
    for(let i=0;i<boxes.length;i++)if(mask&tileBits[i]){
      const {w,h}=boxes[i],area=w*h,lo=Math.min(w,h),hi=Math.max(w,h),choices=[];
      for(const c of components.slice(1))if(area<=c.area&&c.best[lo]>=hi)choices.push(c);
      if(!choices.length)return false;
      for(const c of choices)c.odd+=area%2;
      if(choices.length===1)choices[0].forced+=area;
      else for(const c of choices)c.optional.push(area);
    }
    return components.slice(1).every(c=>Math.abs(c.charge)<=c.odd&&subset(c.area-c.forced,c.optional));
  };
}
export {freeComponentGate};