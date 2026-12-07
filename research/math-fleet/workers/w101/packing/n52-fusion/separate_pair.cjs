"use strict";

// For fixed positions of the other tiles, globally minimize their overlap
// with two movable rectangles under the sole extra condition that the two
// rectangles avoid one another. Every feasible pair is separated along at
// least one axis. Prefix and suffix minima on that axis give an exact minimum.
function bestSeparatePair(side, board, i, j, random=()=>0.5, penalties=null) {
  const stride=side+1;
  function integral(weights){
    const prefix=new Int32Array(stride*stride);
    for(let l=0;l<board.length;l++)if(l!==i&&l!==j){
      const {x,y,width,height}=board[l],x1=x+width,y1=y+height;
      const weight=weights?weights[l]:1;
      prefix[y*stride+x]+=weight;prefix[y*stride+x1]-=weight;
      prefix[y1*stride+x]-=weight;prefix[y1*stride+x1]+=weight;
    }
    for(let y=0;y<side;y++){
      let row=0;
      for(let x=0;x<side;x++){const p=y*stride+x;row+=prefix[p];prefix[p]=row+(y?prefix[p-stride]:0);}
    }
    // Convert cell multiplicities to a summed-area table with a zero border.
    const sum=new Int32Array(stride*stride);
    for(let y=0;y<side;y++){
      let row=0;
      for(let x=0;x<side;x++){row+=prefix[y*stride+x];sum[(y+1)*stride+x+1]=row+sum[y*stride+x+1];}
    }
    return sum;
  }
  function profiles(k,sum) {
    const axes=[[],[]];
    for(let rot=0;rot<=1;rot++){
      const width=k+rot,height=k+1-rot;
      if(width>side||height>side)continue;
      const xs=Array(side-width+1).fill(null),ys=Array(side-height+1).fill(null);
      for(let y=0;y<=side-height;y++)for(let x=0;x<=side-width;x++){
        const cost=sum[(y+height)*stride+x+width]-sum[y*stride+x+width]
          -sum[(y+height)*stride+x]+sum[y*stride+x];
        const oldX=xs[x],oldY=ys[y];
        if((oldX&&oldX.cost<cost)&&(oldY&&oldY.cost<cost))continue;
        const val={k,x,y,width,height,cost};
        if(!oldX||cost<oldX.cost||(cost===oldX.cost&&random()<.08))xs[x]=val;
        if(!oldY||cost<oldY.cost||(cost===oldY.cost&&random()<.08))ys[y]=val;
      }
      axes[0].push(xs);axes[1].push(ys);
    }
    return axes;
  }
  const leftSum=integral(penalties?.[i]),rightSum=penalties?integral(penalties[j]):leftSum;
  const p=profiles(board[i].k,leftSum),q=profiles(board[j].k,rightSum);
  let best=null;
  for(let rev=0;rev<=1;rev++)for(let axis=0;axis<=1;axis++){
    const [a,b]=rev?[q,p]:[p,q];
    for(const left of a[axis])for(const right of b[axis]){
      const length=axis?left[0].height:left[0].width;
      let prior=null;
      for(let t=length;t<right.length;t++){
        const u=left[t-length],v=right[t];
        if(u&&(!prior||u.cost<prior.cost||(u.cost===prior.cost&&random()<.1)))prior=u;
        if(!prior)continue;
        const cost=prior.cost+v.cost;
        if(!best||cost<best.cost||(cost===best.cost&&random()<.1)){
          best={cost,a:rev?v:prior,b:rev?prior:v};
        }
      }
    }
  }
  return best;
}
function overlap(a,b) {
  return Math.max(0,Math.min(a.x+a.width,b.x+b.width)-Math.max(a.x,b.x))*
    Math.max(0,Math.min(a.y+a.height,b.y+b.height)-Math.max(a.y,b.y));
}
function energy(board){
  let value=0;
  for(let i=0;i<board.length;i++)for(let j=0;j<i;j++)value+=overlap(board[i],board[j]);
  return value;
}
module.exports={bestSeparatePair,overlap,energy};
