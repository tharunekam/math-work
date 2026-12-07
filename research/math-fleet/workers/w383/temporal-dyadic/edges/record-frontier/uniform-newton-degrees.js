// Maximum Newton degree for every normalized input at the specified free width.
function degree(word) {
  let len=word.length,d=0;
  while(len>1) {
    const half=len/2;
    let different=false;
    for(let i=0;i<half;i++)if(word[i]!==word[i+half]){different=true;break;}
    if(different){
      d+=half;
      for(let i=0;i<half;i++)word[i]^=word[i+half];
    }
    len=half;
  }
  return word[0]?d:-1;
}
function degreeCensus(j) {
  if(j===0)return {width:0,max:0,witness:0,states:1,hist:{"0":1}};
  const size=2**j,mask=size-1,seen=new Uint8Array(Math.ceil(size/8));
  const hist={};
  let max=-1,witness=0,count=0;
  for(let x=0;x<size;x++){
    if(seen[x>>>3]&(1<<(x&7)))continue;
    let v=x,w=[];
    do{
      const byte=v>>>3,bit=1<<(v&7);
      if(seen[byte]&bit)throw Error('inconsistent cycle');
      seen[byte]|=bit;
      w.push((v>>>(j-1))&1);
      v=((v^((v<<1)|(v<<2)|3))&mask)>>>0;
    }while(v!==x);
    const p=w.length;
    if(p&(p-1))throw Error('non-power period');
    const reference=j<=16?mobius(w):null;
    const d=degree(w);
    if(reference!==null && reference!==d)throw Error("Unequal Newton degrees");
    hist[d]=(hist[d]||0)+1;
    if(d>max){max=d;witness=x;}
    count+=p;
  }
  if(count!==size)throw Error('incomplete');
  return {width:j,max,witness,states:count,hist};
}
function maxOr(a,b){
  let table=new Map([[3,0]]);
  const width=Math.max(1,Math.ceil(Math.log2(Math.max(a,b)+1)));
  for(let bit=width-1;bit>=0;bit--){
    const u=(a>>>bit)&1,v=(b>>>bit)&1,next=new Map();
    for(const [tight,acc] of table)for(const i of [0,1])for(const j of [0,1]){
      if(((tight&1)&&i>u)||((tight&2)&&j>v))continue;
      const state=(i===u?(tight&1):0)|(j===v?(tight&2):0);
      const val=acc+((i|j)*2**bit);
      next.set(state,Math.max(next.get(state)||0,val));
    }
    table=next;
  }
  return Math.max(...table.values());
}

function mobius(v){
 const c=v.slice();
 for(let b=1;b<c.length;b*=2)
   for(let t=0;t<c.length;t++) if(t&b)c[t]^=c[t-b];
 for(let i=c.length-1;i>=0;i--)if(c[i])return i;
 return -1;
}

const rows=Array.from({length:25},(_,j)=>degreeCensus(j));
console.log(JSON.stringify(rows,null,2));
