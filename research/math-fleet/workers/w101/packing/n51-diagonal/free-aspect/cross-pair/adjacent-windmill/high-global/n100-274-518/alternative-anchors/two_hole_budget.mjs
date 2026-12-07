/** Assign the remaining raw oblongs to two rectangular holes. Exact area
 * subset sums respect all raw tiles which can fit only one of the holes.
 */
export function twoHoleBudget(remaining,one,two) {
 const dims=[one,two].map(([a,b])=>[Math.min(a,b),Math.max(a,b)]);
 const area=dims.map(([a,b])=>a*b),forced=[0n,0n],forcedArea=[0,0],flex=[];
 let total=0;
 for(let p=remaining;p;p&=p-1n){
   const bit=p&-p,k=bit.toString(2).length,v=k*(k+1);total+=v;
   const fits=dims.map(([u,w])=>k<=u&&k+1<=w);
   if(!fits[0]&&!fits[1])return null;
   if(fits[0]&&fits[1])flex.push([k,v]);
   else {const j=fits[0]?0:1;forced[j]|=bit;forcedArea[j]+=v;}
 }
 if(total!==area[0]+area[1])throw Error('frame areas do not match the residual');
 const needs=area.map((a,j)=>a-forcedArea[j]);
 if(needs.some(v=>v<0))return null;
 const j=needs[0]<=needs[1]?0:1,target=needs[j],top=1n<<BigInt(target),cap=2n*top-1n;
 let reach=1n;
 for(const [,v] of flex){if(v<=target)reach|=(reach<<BigInt(v))&cap;if(reach&top)break;}
 if(!(reach&top))return null;
 return {forced:forced.map(m=>m.toString(16)),flexible:flex.map(p=>p[0]),needs};
}
