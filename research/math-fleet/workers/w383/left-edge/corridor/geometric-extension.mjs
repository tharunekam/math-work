function segment(z,target,old){
 let {T,i,S,a,b}=z; const W=new Float64Array(32).fill(-1),B=new Float64Array(32).fill(-1),snap=[old];
 let nx=Math.min(target,Math.ceil(i*101/100)),win=nx-128,minFraction=1e8;
 while(i<target && b!==0){
  let u=((~b)<<1)|((~b)>>>31),c=((a^b)<<1)|((a^b)>>>31);
  c^=u&((c<<1)|(c>>>31));u&=(u<<1)|(u>>>31);
  c^=u&((c<<2)|(c>>>30));u&=(u<<2)|(u>>>30);
  c^=u&((c<<4)|(c>>>28));u&=(u<<4)|(u>>>28);
  c^=u&((c<<8)|(c>>>24));u&=(u<<8)|(u>>>24);
  c^=u&((c<<16)|(c>>>16));
  if((((c>>>1)|(c<<31))^(b|c))!==(a|0))throw Error('word mismatch at '+i);
  const s=(S-T)&31,ones=(b>>>s)|(b<<(32-s));S+=32-Math.clz32(ones&(-ones));i++;
  if(i>=win){const m=(~a)&c;for(let k=0;k<32;k++)if((m>>>k)&1){W[k]=B[k];B[k]=i-2;}}
  if(i===nx){const w=Math.min(...W),h=Math.min(...B);if(w<win-2||h<w||i>S)throw Error('short marker buffer');
   if(100*old.white<49*S||100*old.black<49*S)throw Error('49% criterion at '+i);minFraction=Math.min(minFraction,100*old.white/S);
   old={i,S,white:w,black:h};snap.push(old);
   nx=Math.min(target,Math.ceil(i*101/100));win=nx-128;W.fill(-1);B.fill(-1);
  }
  a=b;b=c>>>0;
 }
 if(i!==target)throw Error('zero before target at '+i);
 return {target,minimum_fraction:minFraction,checkpoints:snap,last:{i,S,a,b,T},finalMarks:old};
}
const T=117324,base={i:250000000,S:501066836,prev:2412779648,cur:3673893718,white:249999987,black:249999994};
const trunk=segment({i:base.i,S:base.S,a:2412779648,b:3673893718,T},1420878968,base);
if(trunk.last.b!==0||trunk.last.a!==799911479||trunk.last.S!==2848126829)throw Error('common trunk mismatch');
const guard={i:trunk.last.i,S:trunk.last.S,white:1420877969,black:1420877969};
if(trunk.finalMarks.white<guard.white||trunk.finalMarks.black<guard.black)throw Error('missing common marker');
let word=0,bit=0;for(let t=0;t<31;t++){bit^=(trunk.last.a>>>t)&1;word|=bit<<(t+1);}word>>>=0;
const roots=[word,(~word)>>>0];
if(!roots.every(c=>((((c>>>1)|(c<<31))^c)>>>0)===trunk.last.a))throw Error('cyclic white-driver equation');
const phases=roots.map(c=>segment({i:trunk.last.i+1,S:trunk.last.S,a:0,b:c,T},2107985254,guard));
const maxSettled=Math.max(...phases.map(p=>p.finalMarks.S)),white=Math.min(...phases.map(p=>p.finalMarks.white)),black=Math.min(...phases.map(p=>p.finalMarks.black));
if(maxSettled!==4225489049||white!==2107985238||black!==2107985243)throw Error('global final endpoint mismatch');
console.log(JSON.stringify({trunk,phases,maxSettled,white,black,proportionalThrough:Math.floor(100*white/49)},null,2));
