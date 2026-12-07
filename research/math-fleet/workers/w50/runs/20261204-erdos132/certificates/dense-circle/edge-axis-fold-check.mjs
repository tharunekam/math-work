function verify(){
 const rows=[];
 for(let h=3;h<=128;++h){
  const old=new Map(),spoke=new Map();
  for(let i=0;i<h;++i){
   for(let j=0;j<i;++j){const k=Math.min(i-j,h-i+j);old.set(k,(old.get(k)||0)+1)}
   const a=(2*i-1+2*h)%(2*h),k=Math.min(a,2*h-a);spoke.set(k,(spoke.get(k)||0)+1);
  }
  if(old.size!==Math.floor(h/2)||spoke.size!==Math.ceil(h/2)||Math.max(...old.values())>h||Math.max(...spoke.values())>2)throw Error("fold");
  rows.push([h,h+1,old.size,spoke.size,old.size+spoke.size,Math.max(...old.values()),Math.max(...spoke.values())]);
 }
 return {columns:["polygon_order","sites","old_lengths","spoke_lengths","rare","largest_old_frequency","largest_spoke_frequency"],rows};
}
console.log(JSON.stringify(verify(),null,2));
