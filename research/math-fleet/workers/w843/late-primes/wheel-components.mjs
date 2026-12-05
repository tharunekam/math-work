function runWheelComponents(){
 const P=[3,5,7,11,13,17,19];const max=10,output=[];let M=1,used=[];
 for(const p of P){
   M*=p;used.push(p);const allowed=new Uint8Array(M).fill(1);for(const q of used)for(let n=0;n<M;n+=q)allowed[n]=0;
   const U=[];for(let i=0;i<M;i++)if(allowed[i])U.push(i);
   const gaps=U.map((x,i)=>(i+1<U.length?U[i+1]:U[0]+M)-x);
   for(let k=1;k<=max;k++){if(output.some(r=>r.k===k))continue;
     const cut=gaps.findIndex(v=>v>k);if(cut<0)continue;
     let span=0,t0=0,examples=[],diameter=0,componentCount=0;
     for(let j=1;j<=gaps.length;j++){
       const i=(cut+j)%gaps.length;
       if(span===0)t0=U[i];
       if(gaps[i]>k){
         componentCount++;if(span>diameter){diameter=span;examples=[t0];}else if(span===diameter&&examples.length<4)examples.push(t0);
         span=0;
       }else span+=gaps[i];
     }
     output.push({k,prime_cutoff:p,odd_period:M,diameter,components:componentCount,sample_starts:examples});
   }
   if(output.length>=max)break;
 }
 return output;
}

function checkBarriers(){
 const counts={profiles:0,coverage_at_first_barrier:{},max_first:0,sharp_witness:null};
 for(let u=0;u<15;u++)for(let d=0;d<15;d++){
  if(d%3===0||d%5===0)continue;
  for(let a=0;a<3;a++)for(let b=0;b<5;b++){
   const hit=i=>{const n=u+d*i;return n%3===a||n%5===b};
   if(hit(0))continue;
   let j=1;while(j<=15&&!(hit(j)&&hit(j+1)))j++;
   if(j>9)throw Error('missing length-two obstruction');
   counts.profiles++;counts.coverage_at_first_barrier[j]=(counts.coverage_at_first_barrier[j]||0)+1;
   if(j>counts.max_first){counts.max_first=j;counts.sharp_witness={u,d,a,b,j};}
  }
 }
 return counts;
}

process.stdout.write(JSON.stringify({components: runWheelComponents(), double_barrier: checkBarriers()}, null, 2) + "\n");
