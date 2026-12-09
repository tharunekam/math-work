'use strict';
function eightSubsetHues(n){
 const p=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)p.push((1<<i)|(1<<j));
 const count=t=>{let k=0;for(;t;t&=t-1)k++;return k;},hues=[1,2,4,8,16,32,128],subsets=[];
 for(let v=0;v<1<<n;v++)if(count(v)===8)subsets.push(p.flatMap((e,j)=>(e&v)===e?[j]:[]));
 return function step(d){let changed=false;
  for(const e of subsets){let fixed=0;for(const j of e)if(!(d[j]&(d[j]-1)))fixed|=d[j];
   const need=191&~fixed;if(!need)continue;const available=e.filter(j=>d[j]&need),h=hues.filter(t=>(t&need)&&available.filter(j=>d[j]&t).length<=count(need));
   const su=1<<h.length;for(let k=1;k<su;k++){let S=0;for(let i=0;i<h.length;i++)if(k&(1<<i))S|=h[i];const l=count(k),slots=[];for(const j of available)if(d[j]&S){slots.push(j);if(slots.length>l)break;}
    if(slots.length<l)return {ok:false,rule:'eight-hue-Hall'};
    if(slots.length===l)for(const j of slots){const v=d[j]&S;if(v!==d[j]){d[j]=v;changed=true;}}
   }
  }return {ok:true,changed};
 };
}
module.exports={eightSubsetHues};
