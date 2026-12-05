function certified_gap_window(width,start,period){
 const M=(1n<<BigInt(width))-1n, next=x=>((x<<2n)^((x<<1n)|x))&M;
 let x=1n;for(let t=0;t<start;t++)x=next(x);
 const initial=x; const phases=[];
 for(let t=0;t<period;t++){
  const marks=[];for(let i=width-3;i>=0&&marks.length<2;i--)if(!((x>>BigInt(i))&1n)&&((x>>BigInt(i+2))&1n))marks.push(i);
  if(marks.length<2)throw Error('missing double mark');
  phases.push({phase:t,right:marks[0],second_right:marks[1],suffix_hex:(x>>BigInt(width-64)).toString(16).padStart(16,'0')});
  x=next(x);
 }
 if(x!==initial)throw Error('prefix was not on its claimed cycle');
 return {width,start,period,white_saving:Math.min(...phases.map(s=>s.second_right)),black_saving:Math.min(...phases.map(s=>s.right)),phases};
}
function initialWords(){const W=87868,T=117324,mask=(1n<<BigInt(W))-1n;let x=1n,prev=0,cur=0;for(let t=0;t<=T+31;t++){if(t>=T){let tag=Number((x>>87866n)&3n);prev=(prev|((tag&1)<<(t-T)))>>>0;cur=(cur|(((tag>>>1)&1)<<(t-T)))>>>0;}x=((x<<2n)^((x<<1n)|x))&mask;}return {T,W,prev,cur};}
function geometricScan(z,target){
 const {T,W,prev:aa,cur:bb}=z;let i=W-1,S=T,a=aa,b=bb;
 const checkpoints=[], white=new Float64Array(32).fill(-1),black=new Float64Array(32).fill(-1);
 let nextAt=Math.min(target,Math.ceil(i*101/100)),startUpdate=nextAt-128,min100=1e8,
   last={i,S,white:87835,black:87845};checkpoints.push(last);
 const rot=(x,s)=>(x<<s)|(x>>>(32-s)),ror=(x,s)=>(x>>>s)|(x<<(32-s));
 while(i<target&&b!==0){
   let u=rot(~b,1),c=rot(a^b,1);
   for(let k=1;k<=16;k*=2){c^=u&rot(c,k);u&=rot(u,k);}
   if(u!==0||((ror(c,1)^(b|c))>>>0)!==(a>>>0))throw Error('bad temporal recurrence');
   const ones=ror(b,(S-T)%32)>>>0;S+=32-Math.clz32(ones&(-ones));i++;
   if(i>=startUpdate){const m=(~a)&c;for(let j=0;j<32;j++)if((m>>>j)&1){white[j]=black[j];black[j]=i-2;}}
   if(i===nextAt){
      let w=Math.min(...white),h=Math.min(...black);if(w<startUpdate-2||h<w)throw Error('short marker buffer');
      if(100*last.white<49*S ||100*last.black<49*S || last.i>last.S)throw Error('49 percent criterion at '+i);
      min100=Math.min(min100,100*last.white/S);
      const ck={i,S,prev:b>>>0,cur:c>>>0,white:w,black:h};checkpoints.push(ck);last=ck;
      nextAt=Math.min(target,Math.ceil(i*101/100));startUpdate=nextAt-128;
      white.fill(-1);black.fill(-1);
   }
   a=b;b=c>>>0;
 }
 if(i!==target)throw Error('zero reached early at '+i);
 return {target,denominator:100,savingNumerator:49,least_saving_percent:min100,checkpoints};
}
function directEarly(T=117324){
 const W=T+256,M=(1n<<BigInt(W))-1n;let x=1n,same=0,last=2,start=0,bad=[],longest=0,ndone=0,lastC=0,maxrun=[];
 function close(end){let length=end-start;if(start>=T)return;
   for(let i=start;i<Math.min(T,end)&&100*(end-i)>51*i;i++)bad.push([i,end-i,last]);
   if(length>longest){longest=length;maxrun.push([start,length,last]);}
   ndone++;
 }
 for(let t=0;t<W;t++){const b=Number((x>>BigInt(t))&1n);if(b!==last){if(last<2)close(t);start=t;last=b;if(t>=T){lastC=t;break;}}
 x=((x<<2n)^((x<<1n)|x))&M;}
 if(!lastC)throw Error('prefix not closed');return {T,W,through:lastC,closedRuns:ndone,violations:bad,leastStart:bad.at(-1)[0]+1,records:maxrun};
}
const start=certified_gap_window(87868,117324,32),z=initialWords();
if(start.white_saving!==87835||start.black_saving!==87845||z.prev!==0||z.cur!==217903875)throw Error('seed phase mismatch');
const full=geometricScan(z,Number(process.argv[2]||250000000)),small=directEarly();
if(small.leastStart!==4)throw Error('early range mismatch');
console.log(JSON.stringify({initial:z,early:small,classification:full},null,2));
