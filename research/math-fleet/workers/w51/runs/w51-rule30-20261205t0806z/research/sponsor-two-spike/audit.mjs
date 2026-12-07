// Compact moving cone using the sponsor's exact 28-tick feed.
function audTwo(n,w,offs,chunk=4096){let table=[0,0,0,3,0,3,0,3,0,0,1,2,1,3,1,3,0,0,3,1,2,2,2,3,0,1,2,3];let masks=[278,17333,9765,32125,321,17251,9814,32213,277];const D=1+7*n,A=D-16,mask=(1n<<BigInt(w+1))-1n,results=[];let s=offs.reduce((v,j)=>v|(1n<<BigInt(j)),0n);for(let t=0;t<A;){let start=s,f=t,k=Math.min(chunk,A-t);for(let j=0;j<k;j++,t++){const p=4n*s+BigInt(table[t%28]);s=(s^((p>>1n)|p))&mask;}results.push({t:f,k,start:start.toString(),end:s.toString()});}let stem=0n;for(let i=0;i<16;i++){let slot=i<8?i:8+(i-8)%7;if(masks[1+(A-1)%8]>>slot&1)stem|=1n<<BigInt(i);}const y=(s<<16n)|stem;let x=y,bits=[];for(let j=0;j<17+w;j++){bits.push(Number(x&1n));x=(x>>1n)^(x|(2n*x));}let first=-1;for(let i=0;i<=w;i++){const ok=(D+i)%2===1?bits[16+i]:(bits[14+i]|bits[16+i]);if(!ok){first=i;break;}}if(first!==w)throw Error("Incorrect full G-word suffix "+first);return {n,w,packed_width:w+1,offsets:offs,cut:D,sample_time:A,stem:Number(stem),packed:s.toString(),sample_row:y.toString(),tail_bits:bits.slice(14),first_failed_offset:first,blocks:results};}
// Independent two-word evolution starting at the preceding 15-site cone.
function directTwo(q0,offsets,K=62){const masks=[278,17333,9765,32125,321,17251,9814,32213,277];const phase=t=>t===0?0:1+(t-1)%8,slot=d=>d<8?d:8+(d-8)%7,bg=(t,d)=>d<0?0:(masks[phase(t)]>>slot(d))&1;
 const gates=Array.from({length:56},(_,t)=>[bg(t,140-t),bg(t,139-t)]);const eh=2**(K-32)-1;let records=[],best=[];
 for(let pass=0;pass<1;pass++){let lo=offsets.reduce((v,j)=>v|(j<32?1<<j:0),0),hi=offsets.reduce((v,j)=>v|(j>=32?1<<(j-32):0),0),high=-100,choice=null;
 for(let t=0;t<=7*(q0-2);t++){
  if(t===7*(q0-2)){let q=t/7+2,D=1+7*q,l=lo,h=hi,old=!!bg(D%2?D-1:D-2,0);for(let j=0;j<15;j++){let a=bg(t+j,14-j),b=bg(t+j,13-j);let nh=(h^((h<<1)|(l>>>31)|(h<<2)|(l>>>30)))&eh;l=l^((l<<1)|a|(l<<2)|(a<<1)|b);h=nh;}
   for(let u=0;u<K;u++){
    if((D+u)%2===1 ? !(l&1) : !(old||(l&1))){const H=D+u,A=q+2+offsets.filter(e=>e<u).length,ex=H-7*A;
      if(ex>high){high=ex;choice={q,offsets,u,H,A,ex};if(ex>9)records.push(choice);}break;}
    if((D+u)%2===0)old=!!(l&1);const nl=((l>>>1)|(h<<31))^(l|(l<<1)),nh=((h>>>1)^(h|(h<<1)|(l>>>31)))&eh;l=nl;h=nh;
   }
  }
  const [g,b]=gates[t%56],nh=(hi^((hi<<1)|(lo>>>31)|(hi<<2)|(lo>>>30)))&eh;
  lo^=(lo<<1)|g|(lo<<2)|(g<<1)|b;hi=nh;
 }best.push(choice);}
 return{best,records};}
const C=[[813643,52,[17,39]],[5032523,53,[17,40]],[3587739,57,[9,27]],[7782043,58,[9,27]]];
const results=C.map(([n,w,offsets])=>{const x=audTwo(n,w,offsets,28672),r=directTwo(n,offsets,62).best[0];if(r.H!==x.cut+x.first_failed_offset || r.A!==n+4)throw Error("Independent methods differ");return {n,offsets,delay:x.first_failed_offset,first_failed_test:r.H,weight:r.A,excess:r.ex,preceding_excess:r.ex-1,packed_width:x.packed_width,sample_time:x.sample_time,sample_row:x.sample_row};});
process.stdout.write(JSON.stringify(results,null,2)+"\n");
