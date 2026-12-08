// Direct 90-site arithmetic-progression validation for every deletion witness of an irreducible premise.
export function verifyDictionary(study,positive,cap,physicalCuts){
  const literal=new Set(positive),closed=physicalCuts(positive,cap),occupied=new Uint8Array(90);
  const quads=[];for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++)quads.push(a,a+d,a+2*d,a+3*d);
  const count=w=>{let k=0;for(let j=0;j<45;j++)k+=Math.floor(w/2**j)%2;return k;};
  function evaluate(w,p){
    if(!literal.has(p))throw Error('not a positive');
    let n=2**22-1,f=2**23-1;
    for(let i=0;i<45;i++)occupied[i]=Math.floor(w/2**i)%2;
    for(let i=0;i<22;i++)occupied[45+i]=(p>>>i)&1;
    for(let i=0;i<quads.length;i+=4){
      const a=quads[i],b=quads[i+1],c=quads[i+2],d=quads[i+3];
      const total=occupied[a]+occupied[b]+occupied[c]+occupied[d];
      if(total===4)throw Error('ineligible positive premise');
      if(total<3)continue;
      const bit=!occupied[a]?a:!occupied[b]?b:!occupied[c]?c:d;
      if(bit>=67)f&=~(1<<(bit-67));else if(bit>=45)n&=~(1<<(bit-45));
    }
    if(cap[n]+cap[f]<20||cap[n+((f&1)*2**22)]+cap[f>>>1]<20)throw Error('failed deletion witness');
  }
  const family=new Set(),weights={};let deletions=0;
  for(const [w,witness] of study.states){
    if(family.has(w)||!closed.excludes(w)||witness.length!==count(w))throw Error('invalid dictionary');
    family.add(w);weights[witness.length]=(weights[witness.length]||0)+1;
    let prior=-1;for(const [i,p] of witness){if(i<=prior||Math.floor(w/2**i)%2!==1)throw Error('invalid domain');evaluate(w-2**i,p);deletions++;prior=i;}
  }
  for(const [root,kind,first,last] of study.rows)for(const w of [first,last])
    if(!family.has(w)||(BigInt(root)&BigInt(w))!==BigInt(w)||kind<1||kind>3)throw Error('invalid original projection');
  return {roots:study.rows.length,family:family.size,all_deletions:deletions,weights,geometric_work:closed.counts};
}