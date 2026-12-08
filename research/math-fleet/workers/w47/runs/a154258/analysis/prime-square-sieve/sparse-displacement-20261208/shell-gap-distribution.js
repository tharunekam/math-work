"use strict";
function shellGaps(root, observe=null){
 const m=BigInt(root),limit=2n*m,f=[0n,1n];while(f.at(-1)<=64n*m)f.push(f.at(-1)+f.at(-2));
 function tenthPower(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/10));for(;;){let y=(9n*x+n/x**9n)/10n;if(y>=x){if(x**10n>n||(x+1n)**10n<=n)throw Error("integer root");return x;}x=y;}}
 const levels=Array.from({length:11},(_,k)=>tenthPower(m**BigInt(k)));
 const lists=Array.from({length:2},(_,p)=>Array.from({length:2},(_,tj)=>{let z=[];for(let i=2;i<f.length-1;i++){
 const e=Number(f[i]&1n);if((e||tj)&&((e+tj)%2===p))z.push([f[i],i]);}return z;}));
 function one(parity){
 const heap=[],left=Array(11).fill(0),right=left.slice(),both=left.slice(),boundary=Array.from({length:11},()=>Array(11).fill(0)),relative=Array(11).fill(0);
 let inputs=0,pairs=0,unique=0,multiple=0,missingLower=0,previous=null,current=null,distinct=0,maxGap=0n,maxAt=null;
 const lt=(a,b)=>a.v<b.v;
 function push(z){let i=heap.length;heap.push(z);while(i){let k=(i-1)>>>1;if(!lt(z,heap[k]))break;heap[i]=heap[k];i=k;}heap[i]=z;}
 function pop(){let out=heap[0],z=heap.pop();if(heap.length){let i=0;while(2*i+1<heap.length){let k=2*i+1;if(k+1<heap.length&&lt(heap[k+1],heap[k]))k++;if(!lt(heap[k],z))break;heap[i]=heap[k];i=k;}heap[i]=z;}return out;}
 for(let t=2;t<f.length;t++){const sq=f[t]*f[t];if(sq>64n*m)break;const L=lists[parity][Number(f[t]&1n)];if(L.length)push({t,sq,L,k:0,v:sq+L[0][0]});}
 function record(value,next){
 if(value.v>limit)return;inputs++;pairs+=value.count;if(value.count===1)unique++;else multiple++;
 let dl=previous===null?null:value.v-previous,dr=next-value.v,delta=dl===null||dr<dl?dr:dl;
 if(observe)observe({f,parity,value,dl,dr});
 if(dr<=0n||(dl!==null&&dl<=0n))throw Error("order");if(dl===null)missingLower++;
 if(delta>maxGap){maxGap=delta;maxAt={offset:String(value.v),prior:previous===null?null:String(previous),next:String(next),indices:value.first};}
 let u=value.v;
 for(let k=0;k<levels.length;k++){
 if(dl===null||dl>levels[k])left[k]++;if(dr>levels[k])right[k]++;if(delta>levels[k])both[k]++;
 if(delta>levels[k])for(let e=k;e<levels.length;e++)if(u<=levels[e])boundary[k][e]++;
 }
 const ten=delta**10n;let pow=1n;for(let k=0;k<11;k++){if(ten>pow)relative[k]++;pow*=u;}
 }
 while(heap.length){const z=pop(),val=z.v;
 if(current&&val!==current.v){record(current,val);previous=current.v;if(current.v>limit)break;current=null;distinct++;}
 if(!current)current={v:val,count:0,first:[z.L[z.k][1],z.t]};current.count++;
 z.k++;if(z.k<z.L.length){z.v=z.sq+z.L[z.k][0];if(z.v<=64n*m)push(z);}
 }
 if(previous===null||previous<=limit||missingLower!==1)throw Error("envelope incomplete");
 return {parity,distinct_original_inputs:inputs,eligible_representations:pairs,unique_original_inputs:unique,repeated_original_inputs:multiple,missing_lower:missingLower,thresholds:levels.map(String),no_lower_shift:left,no_higher_shift:right,no_either_shift:both,intersection_u_le_scale_and_gap_gt_scale:boundary,gap_gt_offset_to_k_over_ten:relative,largest_two_sided_gap:String(maxGap),largest_gap_witness:maxAt};
 }
 return {m:String(m),levels:"m^(k/10), k=0..10; comparisons exact",direction:"distances to same-parity original shifts, with unrestricted alternative indices",results:[one(0),one(1)]};
}
if(typeof module!=="undefined")module.exports={shellGaps};
