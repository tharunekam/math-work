function uniqueTriples(row) {
  const counts=new Set();
  for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++)
    for(let k=j;k<row.length;k++) counts.add(row[i]+row[j]+row[k]);
  if(counts.size!==row.length*(row.length+1)*(row.length+2)/6) throw Error('input B3 invariant');
}
function native(row,T,W) {
  uniqueTriples(row);
  const A=new Set(row),D=new Set(),S=new Map(),Q=new Set(),X=new Set();
  for(let j=0;j<row.length;j++) for(let i=0;i<j;i++) D.add(row[j]-row[i]);
  for(const p of W) for(let j=0;j<T.length;j++) {
    X.add(T[j]+p);
    for(let i=0;i<j;i++) {
      const s=T[i]+T[j]+p;
      S.set(s,1+(S.get(s)||0));
    }
  }
  for(const h of row) for(const s of S.keys()) if(h-s+Math.min(...W)>0) Q.add(h-s);
  const badByInput=new Map(), badCenters=new Set();
  let centers=0,matchedTemplate=0,doubleColumns=0,collisionEnergy=0,tailMaximum=0;
  for(let q=1-Math.min(...W);q<=row.at(-1)-Math.min(...X);q++) {
    const masks=W.map(p=>T.filter(a=>D.has(q+p+a)));
    if(masks.some(H=>H.length>2)) throw Error('positive column budget');
    const nd=masks.filter(H=>H.length===2).length;
    if(Boolean(nd)!==Q.has(q)) throw Error('support of native convolution');
    const high=[...S.entries()].filter(([s])=>A.has(q+s));
    const predicted=high.reduce((n,[,m])=>n+m,0);
    if(predicted!==nd) throw Error('double convolution');
    collisionEnergy+=nd*nd-high.reduce((n,[,m])=>n+m*m,0);
    if(!nd) continue;
    centers++;doubleColumns+=nd;
    let allGood=true;
    for(const [s] of high) {
      const shifted=[...X].filter(x=>A.has(s-x));
      if(shifted.some(x=>!D.has(q+x))) throw Error('template false negative');
      const extras=[...X].filter(x=>D.has(q+x)&&!A.has(s-x));
      if(extras.length) {
        allGood=false;badCenters.add(q);
        for(const x of extras) {
          const key=s+','+x;
          if(!badByInput.has(key))badByInput.set(key,new Set());
          badByInput.get(key).add(q+s);
        }
      }
    }
    if(allGood) {
      if(high.length!==1 || nd!==high[0][1]) throw Error('multiplicity on regular center');
      matchedTemplate++;tailMaximum=Math.max(tailMaximum,nd);
    }
    for(let i=0;i<W.length;i++) {
      if(masks[i].length!==2) continue;
      const [a,b]=masks[i], s=W[i]+a+b;
      if(!A.has(q+s))throw Error('missing high');
    }
  }
  const worst=Math.max(0,...[...badByInput.values()].map(h=>h.size));
  const mat=[...S.values()], tot=mat.reduce((a,b)=>a+b,0);
  const pairBudget=tot*tot-mat.reduce((a,b)=>a+b*b,0);
  if(worst>2||badCenters.size>2*S.size*X.size||collisionEnergy>pairBudget) throw Error('exception budget');
  return {sites:row.length,anchors:T,shape:W,positiveCentersWithDouble:centers,totalDoubleColumns:doubleColumns,
    exactTemplateCenters:matchedTemplate,exceptionCenters:badCenters.size,largestExceptionFiber:worst,
    templatePeakOnRegularCenters:tailMaximum,doubleCrossEnergy:collisionEnergy,universalCrossBound:pairBudget};
}
function main() {
  const rows=[
    [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]];
  const out=[];
  for(const row of rows) for(const T of [row.slice(0,4),row.filter((x,i)=>i>0&&i<11&&i%2===1)]) {
    for(const W of [[0],[-9,-4,0,3,11],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[-100,0,27,43,80,161]]) {
      out.push(native(row,T,W));
    }
  }
  return out;
}
if(typeof process!=='undefined'&&process.argv) console.log(JSON.stringify(main(),null,2));