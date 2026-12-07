import {population32,forbidden,reflect45} from '../../../frontier.mjs';
import {availAfterInsertion} from '../../mixed.mjs';
export function coverRouter(tr,fp,cap,survivor){
 const full=(1<<22)-1,eligible=new Map(),popPrefix=new Uint32Array(Math.ceil(survivor.length/128)+1);
 for(let i=0;i<survivor.length;i++)popPrefix[1+(i>>>7)]+=population32(survivor[i]);
 for(let i=1;i<popPrefix.length;i++)popPrefix[i]+=popPrefix[i-1];
 function bankCount(k){const byte=k>>>3,start=(byte>>>7)<<7;let count=popPrefix[byte>>>7];for(let i=start;i<byte;i++)count+=population32(survivor[i]);return count+population32((survivor[byte]||0)&((1<<(k&7))-1));}
 const mustLow=new Uint32Array(tr.low.length),mustHigh=mustLow.slice();for(let id=2;id<tr.low.length;id++){const l=tr.low[id],h=tr.high[id],b=tr.level[id],m0=b<32?1<<b:0,m1=b>=32?1<<(b-32):0;mustLow[id]=l?mustLow[l]&(mustLow[h]|m0):mustLow[h]|m0;mustHigh[id]=l?mustHigh[l]&(mustHigh[h]|m1):mustHigh[h]|m1;}

 const stride=Math.ceil(fp.rules.length/32),lowFit=new Uint32Array(2048*stride),highFit=lowFit.slice();
 for(let i=0;i<fp.rules.length;i++){const w=fp.rules[i].m,k=i>>>5,b=1<<(i&31);lowFit[(w&2047)*stride+k]|=b;highFit[(w>>>11)*stride+k]|=b;}
 for(let b=1;b<2048;b*=2)for(let j=0;j<2048;j++)if(j&b){const at=j*stride,old=(j^b)*stride;for(let x=0;x<stride;x++){lowFit[at+x]|=lowFit[old+x];highFit[at+x]|=highFit[old+x];}}
 const filled=Array.from({length:2048},(_,h)=>{const r=[];for(let i=0;i<stride;i++)if(highFit[h*stride+i])r.push(i);return r;});
 const counters={tested:0,old_witness:0,rows:0,new_witness:0,closed:0,closed_words:0,bank:0,mixed:0,max_cover:0,first_large:null};
 function evaluate(left,prior){counters.tested++;
  const avail=full&~forbidden(left),lo=left|0,hi=Math.floor(left/2**32),front=reflect45(left)%2**22;
  function works(id){counters.rows++;const row=fp.rules[id];if((row.m&avail)!==row.m||(row.ban&front))return false;
   for(let j=0;j<row.lo.length;j++)if((lo&row.lo[j])===row.lo[j]&&(hi&row.hi[j])===row.hi[j])return false;
   const [n,f]=availAfterInsertion(left,row.m);return cap[n]+cap[f]>=20&&cap[n+(f%2)*2**22]+cap[f>>>1]>=20;}
  if(prior>=0&&works(prior)){counters.old_witness++;return prior;}if(!fp.accepts(avail))return -1;
  const l=(avail&2047)*stride,h=avail>>>11,base=h*stride;
  for(const w of filled[h]){let bits=(lowFit[l+w]&highFit[base+w])>>>0;
   while(bits){const q=bits&-bits,id=32*w+31-Math.clz32(q);if(id!==prior&&works(id)){counters.new_witness++;return id;}bits=(bits^q)>>>0;}}
  return -1;
 }
 function run(lo,hi){
  const old={...counters},closures=[],tags=[];let nodes=0,deep=0,visitedWords=0;
  function visit(id,base,ordinal,end,bank0,bank1,hint,knownOpen){
   if(!id||end<=lo||ordinal>=hi)return;nodes++;
   const fullRange=ordinal>=lo&&end<=hi;
   if(fullRange&&bank1-bank0===end-ordinal){tags.push(0);counters.bank+=end-ordinal;visitedWords+=end-ordinal;return;}
   const seed=base+mustLow[id]+mustHigh[id]*2**32,seedWeight=population32(seed|0)+population32(Math.floor(seed/2**32));if(fullRange&&bank1===bank0&&end-ordinal<=128&&seedWeight>=16&&id!==0&&(!tr.low[id]&&id!==1?false:true)){hint=evaluate(seed,hint);
    if(hint<0){tags.push(1);const size=end-ordinal;counters.closed++;counters.closed_words+=size;counters.max_cover=Math.max(counters.max_cover,size);
     if(!counters.first_large&&size>=30)counters.first_large=[seed,ordinal,size,id];if(closures.length<10&&size>=5)closures.push([seed,ordinal,size,id]);visitedWords+=size;return;}knownOpen=true;}
   if(id===1){if(fullRange&&bank1>bank0){counters.bank++;visitedWords++;return;}throw Error('nonbank leaf still admits mixed pair '+base);}
   tags.push(2);const left=tr.low[id],right=tr.high[id],mid=ordinal+tr.counts[left],bm=bankCount(mid),bit=tr.level[id];deep=Math.max(deep,45-bit);
   if(bank1>bank0)counters.mixed++;
   visit(left,base,ordinal,mid,bank0,bm,hint,knownOpen);visit(right,base+2**bit,mid,end,bm,bank1,hint,false);
  }visit(tr.low.length-1,0,0,tr.counts[tr.low.length-1],0,bankCount(tr.counts[tr.low.length-1]),-1,false);
  if(visitedWords!==hi-lo)throw Error('lost coverage');
  const bytes=new Uint8Array(Math.ceil(tags.length/4));for(let j=0;j<tags.length;j++)bytes[j>>>2]|=tags[j]<<(2*(j&3));
  return {bytes,lo,hi,visitedWords,nodes,deep,closures,counts:Object.fromEntries(Object.entries(counters).filter(([k])=>!['max_cover','first_large'].includes(k)).map(([k,v])=>[k,v-old[k]])),max_cover:counters.max_cover};
 }
 return {run,counters,evaluate};
}