// Exact G-language test from WolframInstitute/Rule30PrizeKit at 86e18fa1.
// The test at even t>0 reads both t and t-2.
function sponsorG(n,offset,shape,H){const d=7*n+Number(shape==="sponsor");let y=((1n<<BigInt(7*n))-1n)/127n;if(shape==="sponsor")y=20n+2n*y;if(offset!=null)y+=1n<<BigInt(d+offset);let x=y,old=false,col=0;for(let t=0;t<=H;t++){const b=!!(x&1n);if(!(t===0?!b:t%2?b:(old||b)))return {n,offset,shape,G_length:t,failed_t:t,failed_type:t===0?"initial":t%2?"odd":"two-even-whites",weight:n+(shape==="sponsor"?2:0)+(offset!=null?1:0),G_excess:t-7*(n+(shape==="sponsor"?2:0)+(offset!=null?1:0))};if(t%2===0)old=b;x=(x>>1n)^(x|(x<<1n));}return {n,offset,shape,G_length_at_least:H+1};}
function oneFullMass(q0,offset0,K=55){const masks=[278,17333,9765,32125,321,17251,9814,32213,277];const phase=t=>t===0?0:1+(t-1)%8,slot=d=>d<8?d:8+(d-8)%7,bg=(t,d)=>d<0?0:(masks[phase(t)]>>slot(d))&1;
 const gates=Array.from({length:56},(_,t)=>[bg(t,140-t),bg(t,139-t)]);const eh=2**(K-32)-1;let records=[],best=[];
 for(let offset=offset0;offset<=offset0;offset++){let lo=offset<0?0:offset<32?1<<offset:0,hi=offset>=32?1<<(offset-32):0,high=-100,choice=null;
 for(let t=0;t<=7*(q0-2);t++){
  if(t===7*(q0-2)){let q=t/7+2,D=1+7*q,l=lo,h=hi,old=!!bg(D%2?D-1:D-2,0);for(let j=0;j<15;j++){let a=bg(t+j,14-j),b=bg(t+j,13-j);let nh=(h^((h<<1)|(l>>>31)|(h<<2)|(l>>>30)))&eh;l=l^((l<<1)|a|(l<<2)|(a<<1)|b);h=nh;}
   for(let u=0;u<K;u++){
    if((D+u)%2===1 ? !(l&1) : !(old||(l&1))){const H=D+u,A=q+2+Number(offset>=0&&offset<u),ex=H-7*A;
      if(ex>high){high=ex;choice={q,offset,u,H,A,ex};if(ex>9)records.push(choice);}break;}
    if((D+u)%2===0)old=!!(l&1);const nl=((l>>>1)|(h<<31))^(l|(l<<1)),nh=((h>>>1)^(h|(h<<1)|(l>>>31)))&eh;l=nl;h=nh;
   }
  }
  const [g,b]=gates[t%56],nh=(hi^((hi<<1)|(lo>>>31)|(hi<<2)|(lo>>>30)))&eh;
  lo^=(lo<<1)|g|(lo<<2)|(g<<1)|b;hi=nh;
 }best.push(choice);}
 return{best,records};}
const cases=[[2635,17,18475],[1221,9,8581],[2155,17,15123],[27211,17,190519]];
const out=cases.map(([q,e,h])=>{const full=sponsorG(q,e,"sponsor",h), fast=oneFullMass(q,e).best[0];if(fast.H!==full.G_length)throw Error("Cone disagreement");return {n:q,offset:e,first_failed_test:full.G_length,kind:full.failed_type,row_weight:full.weight,fits:1+7*q+e<full.G_length,...(1+7*q+e<full.G_length?{excess:full.G_length-7*full.weight}:{})};});
console.log(JSON.stringify(out,null,2));
