/** Enumerate an exact population while maintaining the final point forbidden by each earlier triple. */
export function left22(caps,prefix,levels=10) {
  const s=new Uint8Array(45),blocked=new Uint8Array(45),pow=Array.from({length:45},(_,i)=>2**i);
  const result=[];let nodes=0;
  function walk(i,need,word) {
    nodes++;
    if(!need){if(i>=levels||Math.floor(prefix/2**i)===0)result.push(word);return;}
    if(need>caps[45-i])return;
    const at=!!(prefix&(1<<i));
    if(i>=levels||!at)walk(i+1,need,word);
    if((i<levels&&!at)||blocked[i])return;
    s[i]=1;
    const added=[];
    for(let d=1;2*d<=i&&i+d<45;d++)if(s[i-d]&&s[i-2*d]){blocked[i+d]++;added.push(i+d);}
    walk(i+1,need-1,word+pow[i]);
    for(const j of added)blocked[j]--;
    s[i]=0;
  }
  walk(0,22,0);
  return {nodes,words:result};
}