import {population32,forbidden} from '../../../../frontier.mjs';
export function enrich(tree,checker,up,bank,lo,hi,weight=16){
 const n=hi-lo,seg=2**Math.ceil(Math.log2(n)),a=new Uint32Array(2*seg).fill(0xffffffff),
     b=new Uint32Array(2*seg).fill(8191),k=new Uint32Array(2*seg);
 const counter={left:0,bank:0,unary:0,hard:0,plans:0,quick_groups:0,quick_words:0,quick_max:0,cut_groups:0,cut_words:0,hard_words_covered:0,maximum:0,tests:0,nodes:0};
 const {low,high,counts,level}=tree,root=low.length-1;
 function collect(id,base,is){const end=is+counts[id];if(!id||end<=lo||is>=hi)return;
   if(id===1){counter.left++;if(bank[is>>>3]&(1<<(is&7))){counter.bank++;return;}
     const A=((1<<22)-1)&~forbidden(base);if(!(up[A>>>3]&(1<<(A&7)))){counter.unary++;return;}
     const j=seg+is-lo;a[j]=base>>>0;b[j]=Math.floor(base/2**32);k[j]=1;counter.hard++;return;}
   collect(low[id],base,is);collect(high[id],base+2**level[id],is+counts[low[id]]);
 }collect(root,0,0);
 for(let j=seg-1;j>0;j--){a[j]=a[2*j]&a[2*j+1];b[j]=b[2*j]&b[2*j+1];k[j]=k[2*j]+k[2*j+1];}
 function hardTerms(x,y){let l=0xffffffff,h=8191,c=0;x=x-lo+seg;y=y-lo+seg;
   while(x<y){if(x&1){l&=a[x];h&=b[x];c+=k[x++];}if(y&1){y--;l&=a[y];h&=b[y];c+=k[y];}x>>>=1;y>>>=1;}return [(l>>>0)+h*2**32,c];}
 const tags=[],examples=[],hist={};
 function visit(id,base,x,hint,prev){
   const y=x+counts[id];if(!id||y<=lo||x>=hi)return;counter.nodes++;
   if(lo<=x&&y<=hi){
     const [seed,size]=hardTerms(x,y);
     if(!size){tags.push(0);counter.plans++;counter.quick_groups++;counter.quick_words+=y-x;counter.quick_max=Math.max(counter.quick_max,y-x);return;}
     const w=population32(seed|0)+population32(Math.floor(seed/2**32));
     if(size<=128&&w>=weight&&(id===1||low[id])){
      if(prev!==seed){counter.tests++;hint=checker.evaluate(seed,hint);}prev=seed;
      if(hint<0){tags.push(1);counter.plans++;counter.cut_groups++;counter.cut_words+=y-x;counter.hard_words_covered+=size;counter.maximum=Math.max(counter.maximum,y-x);
        hist[size]=(hist[size]??0)+1;if((y-x>=50||size>=30)&&examples.length<10)examples.push({x,y,id,seed,hard:size});
        return;}
     }
     if(id===1)throw Error('positive witness persisted at physical nonbank word '+base);
   }
   tags.push(2);visit(low[id],base,x,hint,prev);visit(high[id],base+2**level[id],x+counts[low[id]],hint,prev);
 }
 const before={...checker.counters};visit(root,0,0,-1,-1);
 if(counter.left!==n||counter.quick_words+counter.cut_words!==n||counter.hard!==counter.hard_words_covered)throw Error('enriched partition');
 const bytes=new Uint8Array(Math.ceil(tags.length/4));for(let i=0;i<tags.length;i++)bytes[i>>>2]|=tags[i]<<(2*(i&3));
 return {lo,hi,counter,work:Object.fromEntries(Object.keys(before).filter(s=>['rows','tested','old_witness','new_witness'].includes(s)).map(s=>[s,checker.counters[s]-before[s]])),hist,examples,bytes};
}
