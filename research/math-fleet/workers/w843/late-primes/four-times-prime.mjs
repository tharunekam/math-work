function twoSurvivorTests() {
 const outputs=[];
 for(const p of [5,7]){
  const period=6*p;let tested=0,double=0,empties=0,largestSingle=0,largestDouble=0;
  const examples=[];let boundary=null;
  for(let parity=0;parity<2;parity++)for(let three=0;three<3;three++){
   const points=Array.from({length:period},(_,i)=>i).filter(n=>n%2!==parity&&n%3!==three);
   for(let mask=1;mask<2**points.length;mask++){
    const old=points.filter((_,i)=>Boolean(mask&(1<<i)));
    let G=0;for(let i=0;i<old.length;i++)G=Math.max(G,i+1<old.length?old[i+1]-old[i]:old[0]+period-old[i]);
    if(G>4*p)continue;
    for(let r=0;r<p;r++){
     const keep=old.filter(n=>n%p!==r);
     if(!keep.length){
      if(G<4*p)throw Error('all previous survivors vanished below the bound');
      empties++;if(!boundary)boundary={old,parity,three,r,G};continue;
     }
     if(G===4*p)continue;
     tested++;
     for(let i=0;i<keep.length;i++){
      const a=keep[i],b=i+1<keep.length?keep[i+1]:keep[0]+period;
      const erased=old.filter(n=>{const j=n>a?n:n+period;return a<j&&j<b;}).map(n=>n>a?n:n+period).sort((x,y)=>x-y);
      if(erased.length>2||(erased.length===2&&erased[1]-erased[0]!==2*p)||b-a>2*G+2*p)throw Error('four-prime bound');
      if(erased.length===2){
       double++;largestDouble=Math.max(largestDouble,b-a);
       if(examples.length===0)examples.push({old,parity,three,r,a,b,erased,G});
      }else largestSingle=Math.max(largestSingle,b-a);
     }
    }
   }
  }
  if(!double||!empties)throw Error('test is vacuous');
  outputs.push({p,period,tested_prefix_and_residue_choices:tested,double_deletion_gaps:double,
   vanished_at_boundary:empties,largest_observed_single_gap:largestSingle,largest_observed_double_gap:largestDouble,
   example:examples[0],boundary});
 }
 return outputs;
}
process.stdout.write(JSON.stringify(twoSurvivorTests(), null, 2) + "\n");
