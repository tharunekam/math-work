/** Count disjoint, labelled macro covers and enumerate any requested exact size. */
function macroPartitions(rectangles,target,count){
  const masks=rectangles.map(r=>BigInt('0x'+r[2])),all=BigInt('0x'+target),by=new Map();
  for(let i=0;i<masks.length;i++)for(let z=masks[i];z;z&=z-1n){
    const bit=z&-z;if(!by.has(bit))by.set(bit,[]);by.get(bit).push(i);
  }
  const memo=new Map([[0n,[1n]]]);
  function coefficients(rem){
    if(memo.has(rem))return memo.get(rem);const a=[];
    for(const i of by.get(rem&-rem)||[]){if(masks[i]&~rem)continue;
      coefficients(rem^masks[i]).forEach((n,j)=>{a[j+1]=(a[j+1]||0n)+n;});}
    memo.set(rem,a);return a;
  }
  const polynomial=coefficients(all),results=[];
  function collect(rem,ids,left){
    if(!rem){if(!left)results.push(ids);return;}
    for(const i of by.get(rem&-rem)||[])if(!(masks[i]&~rem)&&coefficients(rem^masks[i])[left-1])
      collect(rem^masks[i],[...ids,i],left-1);
  }
  if(count!==null&&polynomial[count])collect(all,[],count);
  return {counts:polynomial.map(x=>x.toString()),states:memo.size,results};
}
export {macroPartitions};
