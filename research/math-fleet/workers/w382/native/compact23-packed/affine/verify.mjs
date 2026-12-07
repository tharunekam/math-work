/** Decode and verify the original AffineCover.check inequality in exact integer arithmetic. */
export function verifyPacked(packed,caps,expectedWords,onCertificate=null) {
  const abc='ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/';
  function treeTable(book) {
    const trie={};let code=0,last=0,previous=-1;
    for(const [value,len] of book){
      if(len<last||len===last&&value<=previous)throw Error('noncanonical ordering');
      code*=2**(len-last);let node=trie;
      for(let j=len-1;j>=0;j--){
        if(node.value!==undefined)throw Error('prefix collision');
        const bit=(code>>>j)&1;node[bit]??={};node=node[bit];
      }
      if(Object.keys(node).length||code>=2**len)throw Error('code collision');
      node.value=value;code++;last=len;previous=value;
    }
    return trie;
  }
  const gt=treeTable(packed.tables.geometry),wt=treeTable(packed.tables.weights),den=packed.tables.denominators;
  if(new Set(expectedWords).size!==2892||expectedWords.length!==packed.encoded.length)throw Error('invalid catalogue');
  let leaves=0,splits=0,windows=0,margin=Infinity,maxDepth=0;
  const allowed=new Set();
  for(let index=0;index<packed.encoded.length;index++){
    const [word,total,encoded]=packed.encoded[index],seed=BigInt(word);
    if(word!==expectedWords[index]||seed.toString(2).replace(/0/g,'').length!==23)throw Error('different catalogue header');
    const bytes=[];
    for(let i=0;i<encoded.length;i+=4){
      const chars=encoded.slice(i,i+4),nums=[...chars].map(c=>c==='='?0:abc.indexOf(c));
      if(nums.some(n=>n<0)||nums.length!==4)throw Error('bad armoring');
      const v=nums[0]*262144+nums[1]*4096+nums[2]*64+nums[3];
      bytes.push(v>>>16);if(chars[2]!=='=')bytes.push(v>>>8&255);if(chars[3]!=='=')bytes.push(v&255);
    }
    if(bytes.length!==Math.ceil(total/8))throw Error('row byte length differs');
    let cursor=0;
    function bit(){if(cursor>=total)throw Error('truncated stream');const n=cursor++;return bytes[Math.floor(n/8)]>>>(n%8)&1;}
    function uint(k){let x=0;for(let i=0;i<k;i++)x+=bit()*2**i;return x;}
    function symbol(root){let t=root;while(t.value===undefined){t=t[bit()];if(!t)throw Error('undefined prefix');}return t.value;}
    const yes=Array.from({length:90},(_,i)=>i<45&&Boolean(seed>>BigInt(i)&1n)),no=Array.from({length:90},(_,i)=>i<45&&!yes[i]);
    function check(depth){
      maxDepth=Math.max(maxDepth,depth);
      if(bit()){
        const i=45+uint(6);if(i>=90||yes[i]||no[i])throw Error('invalid physical fork');
        splits++;
        yes[i]=true;const present=check(depth+1);yes[i]=false;
        no[i]=true;const absent=check(depth+1);no[i]=false;
        return ['s',i,present,absent];
      }
      const q=den[uint(4)],len=uint(7),rows=[],coefficient=Array(90).fill(0);
      if(!Number.isSafeInteger(q)||q<1)throw Error('bad denominator');
      let cost=0;
      for(let j=0;j<len;j++){
        const geo=symbol(gt),a=geo%90,rest=Math.floor(geo/90),d=rest%29+1,k=Math.floor(rest/29)+1;
        const z=q===1?1:symbol(wt),w=z||q,cap=caps[k];
        if(!Number.isSafeInteger(cap)||w<1||a+(k-1)*d>=90)throw Error('invalid affine window');
        allowed.add(k);rows.push([a,d,k,cap,w]);cost+=cap*w;
        for(let p=0;p<90;p++)if(p>=a&&(p-a)%d===0&&(p-a)/d<k)coefficient[p]+=w;
      }
      let lhs=cost,rhs=q*41;
      for(let p=0;p<90;p++){
        if(!no[p])lhs+=Math.max(0,q-coefficient[p]);
        if(yes[p])rhs+=Math.max(0,coefficient[p]-q);
      }
      if(!Number.isSafeInteger(lhs)||!Number.isSafeInteger(rhs)||lhs>=rhs)throw Error('false stock inequality');
      leaves++;windows+=len;margin=Math.min(margin,rhs-lhs);
      return ['l',q,rows];
    }
    const tree=check(0);
    if(bit()!==1||cursor!==total||bytes.at(-1)>>>(total%8||8)!==0)throw Error('invalid row terminator or padding');
    if(onCertificate)onCertificate(word,tree);
  }
  return {rows:packed.encoded.length,splits,leaves,windows,strict_minimum_margin:margin,
    max_depth:maxDepth,widths:[...allowed].sort((a,b)=>a-b)};
}
