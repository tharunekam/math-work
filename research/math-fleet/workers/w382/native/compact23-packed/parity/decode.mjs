/** Read the matching stream and independently recover the original universal factoradic codes. */
export function decodeParity(payload) {
  const alphabet='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_', data=payload.data;
  if(data.length!==Math.ceil(payload.bits/6))throw Error('wrong packed length');
  let pos=0;
  function bit(){
    if(pos>=payload.bits)throw Error('truncated stream');
    const val=alphabet.indexOf(data[Math.floor(pos/6)]);if(val<0)throw Error('invalid symbol');
    return val>>(pos++%6)&1;
  }
  const nat=n=>{let out=0;for(let i=0;i<n;i++)out+=bit()*2**i;return out;};
  const gamma=()=>{let zeros=0;while(!bit())if(++zeros>45)throw Error('invalid prefix');return 2**zeros+nat(zeros);};
  function choose(n,k){if(k>n)return 0;let row=[1];for(let i=0;i<n;i++)row=Array.from({length:i+2},(_,j)=>(row[j-1]||0)+(row[j]||0));return row[k];}
  const result=[];
  for(const f of payload.families){
    if(pos!==f.bitOffset)throw Error('misaligned family');
    const p=f.p,k=f.k,m=22+p,L=Math.ceil(m/2),R=Math.floor(m/2),rows=[],combs=Array.from({length:L+1},(_,n)=>Array.from({length:L+1},(_,t)=>choose(n,t)));
    const marks=Array.from({length:L},()=>Array.from({length:R},()=>[]));
    for(let a=0;a<45;a++)for(let d=1;a+3*d<45;d++){
      const q=[a,a+d,a+2*d,a+3*d],s=q.filter(j=>(j&1)===p),t=q.filter(j=>(j&1)!==p);
      if(s.length!==2||t.length!==2)continue;
      const u=(t.find(j=>((j>>1)&1)===0)>>1)>>1,v=(t.find(j=>((j>>1)&1)===1)>>1)>>1;
      marks[u][v].push(2**(s[0]>>1)+2**(s[1]>>1));
    }
    let word=-1;
    for(let n=0;n<f.rows;n++){
      word+=gamma();if(word>=2**(23-p))throw Error('fixed support exceeds board');
      const absent=gamma()-1+L-R;
      if(absent>L)throw Error('invalid missing class');
      let rank=nat(Math.ceil(Math.log2(combs[L][absent]))),used=2**L-1;
      if(rank>=combs[L][absent])throw Error('out-of-range subset');
      for(let t=absent,limit=L-1;t>0;t--){while(combs[limit][t]>rank)limit--;used-=2**limit;rank-=combs[limit][t];limit--;}
      if(rank)throw Error('residual missing rank');
      let z=gamma()-1,rank2=0,mult=1,available=Array.from({length:R},(_,v)=>v);
      for(let i=0;i<L;i++)if(used&(1<<i)){
        const legal=available.filter(v=>marks[i][v].some(b=>(b&word)===b));
        if(!legal.length)throw Error('no legal edge');const v=legal[z%legal.length];z=Math.floor(z/legal.length);
        const universal=available.indexOf(v);rank2+=mult*universal;mult*=available.length;available.splice(universal,1);
      }
      if(z)throw Error('rank exceeds local choices');rows.push([word,rank2*2**L+used]);
    }
    if(pos!==f.bitOffset+f.bits)throw Error('wrong family length');
    result.push({p,k,m,target:23-k,rows});
  }
  if(pos!==payload.bits)throw Error('unconsumed data');
  if(pos%6&&alphabet.indexOf(data.at(-1))>>pos%6)throw Error('noncanonical tail');
  return result;
}
