/** Enumerate all label assignments to two prescribed rectangles. The halves
 * are joined at the exact area of the first rectangle after including labels
 * whose dimensions force them into that rectangle.
 */
export function exactHoleSplits(sizes,word,maxFlexible=26) {
  const dims=sizes.map(([u,v])=>[Math.min(u,v),Math.max(u,v)]),area=dims.map(([u,v])=>u*v);
  const bits=BigInt('0x'+word),forced=[0n,0n],paid=[0,0],free=[];let total=0;
  for(let m=bits;m;m&=m-1n){
    const b=m&-m,k=b.toString(2).length,p=k*(k+1);total+=p;
    const fits=dims.map(([u,v])=>k<=u&&k+1<=v);
    if(!fits[0]&&!fits[1])return {complete:true,assignments:[]};
    if(fits[0]&&fits[1])free.push([b,p]);else {const i=fits[0]?0:1;forced[i]|=b;paid[i]+=p;}
  }
  if(total!==area[0]+area[1])throw Error('wrong combined areas');
  if(free.length>maxFlexible)return {complete:false,flexible:free.length};
  const target=area[0]-paid[0],half=free.length>>1;
  function sums(list){
    const rows=[[0,0n]];for(const [bit,v] of list){const n=rows.length;
      for(let i=0;i<n;i++){const [cost,m]=rows[i];if(cost+v<=target)rows.push([cost+v,m|bit]);}
    }
    return rows;
  }
  const right=new Map;
  for(const [cost,m] of sums(free.slice(half))){if(!right.has(cost))right.set(cost,[]);right.get(cost).push(m);}
  const assignments=[];
  for(const [cost,a] of sums(free.slice(0,half)))for(const b of right.get(target-cost)??[]){
    const first=forced[0]|a|b;assignments.push([first.toString(16),(bits^first).toString(16)]);
  }
  return {complete:true,flexible:free.length,assignments};
}
