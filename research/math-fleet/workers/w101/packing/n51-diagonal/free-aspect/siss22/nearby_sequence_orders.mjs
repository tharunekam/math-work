// Enumerate changes of at most radius adjacent transpositions across the two
// floorplan orders. Inserting the original entry i between positions i-d and i
// adds exactly d inversions. Choosing insertions in increasing index order
// gives each nearby permutation once.
export function nearbySequenceOrders(labels,side,first,second,radius,orient,maxOrientationNodes=100000) {
  const n=labels.length;
  if(!Number.isInteger(radius)||radius<0||n>32)throw Error("unsupported search size");
  const A=first.slice(),B=second.slice(),rank=new Int16Array(n),
    widthEnd=new Int16Array(n),heightEnd=new Int16Array(n);
  const stats={orderPairs:0,baseTooWide:0,orientationTests:0,incompatible:0,limited:0,orientationNodes:0};
  let witness=null;
  function ordersFit() {
    B.forEach((value,i)=>{rank[value]=i;});
    for(let p=0;p<n;p++){
      const j=A[p];let x=0,y=0;
      for(let q=0;q<p;q++){const i=A[q];if(rank[i]<rank[j]){if(widthEnd[i]>x)x=widthEnd[i];}
        else if(heightEnd[i]>y)y=heightEnd[i];}
      widthEnd[j]=x+labels[j];heightEnd[j]=y+labels[j];
      if(widthEnd[j]>side||heightEnd[j]>side)return false;
    }
    return true;
  }
  function test(){
    stats.orderPairs++;if(!ordersFit()){stats.baseTooWide++;return;}
    stats.orientationTests++;const result=orient(labels,A,B,side,{cap:maxOrientationNodes});
    stats.orientationNodes+=result.nodes||0;
    if(result.result==="witness")witness={first:A.slice(),second:B.slice(),tiles:result.tiles};
    else if(result.result==="limited")stats.limited++;
    else stats.incompatible++;
  }
  function vary(order,start,left,emit) {
    emit(left);
    if(witness||!left)return;
    for(let i=start;i<n&&!witness;i++){
      const item=order[i],max=Math.min(i,left);
      for(let d=1;d<=max&&!witness;d++){
        order[i-d+1]=order[i-d];order[i-d]=item;
        vary(order,i+1,left-d,emit);
      }
      // Move the item from its actual current slot back to its original slot.
      const at=order.indexOf(item);for(let j=at;j<i;j++)order[j]=order[j+1];order[i]=item;
    }
  }
  vary(A,1,radius,left=>vary(B,1,left,test));
  return {radius,stats,witness};
}
