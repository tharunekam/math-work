/** Exact weighted hitting certificate for a specified gap width. Any
 * complete row uses a full permitted subset of labels. A hitting subset
 * must therefore occupy every row, and each of its labels supplies at
 * most k+1 rows. An incumbent always gives a valid necessary bound;
 * a finished search certifies the best such 0/1 bound. */
function gapHitting(labels,gap,{limit=200000}={}) {
  const n=labels.length,rows=[],seen=new Set();
  function generate(i,need,ids) {
    if(!need){const k=ids.join(',');if(!seen.has(k)){seen.add(k);rows.push(ids.slice());}return;}
    for(let j=i;j<n&&labels[j]<=need;j++)for(const w of [labels[j],labels[j]+1])if(w<=need){
      ids.push(j);generate(j+1,need-w,ids);ids.pop();}
  }
  generate(0,gap,[]);if(!rows.length)return {status:'no-width',gap};
  rows.sort((a,b)=>a.length-b.length);
  let best=labels.reduce((s,k)=>s+k+1,0),chosen=labels.map((_,i)=>i),nodes=0,capped=false;
  function visit(left,set,cost){
    if(++nodes>limit){capped=true;return;}
    if(cost>=best)return;if(!left.length){best=cost;chosen=set.slice();return;}
    let bound=0,used=0n;for(const r of left){
      const mask=r.reduce((m,i)=>m|1n<<BigInt(i),0n);if(!(mask&used)){
        bound+=Math.min(...r.map(i=>labels[i]+1));used|=mask;}}
    if(cost+bound>=best)return;
    const first=left[0].slice().sort((a,b)=>
      left.filter(r=>r.includes(b)).length/(labels[b]+1)-left.filter(r=>r.includes(a)).length/(labels[a]+1));
    for(const i of first){set.push(i);visit(left.filter(r=>!r.includes(i)),set,cost+labels[i]+1);set.pop();if(capped)break;}
  }
  visit(rows,[],0);const witness=chosen.map(i=>labels[i]);
  if(!rows.every(r=>r.some(i=>chosen.includes(i))))throw Error('Invalid transversal');
  return {status:capped?'incumbent':'optimal',gap,rowPatterns:rows.length,nodes,capacity:best,labels:witness};
}
export {gapHitting};