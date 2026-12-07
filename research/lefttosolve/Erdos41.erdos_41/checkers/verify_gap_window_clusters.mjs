function uniqueTriples(row) {
  const counts=new Set();
  for(let i=0;i<row.length;i++) for(let j=i;j<row.length;j++)
    for(let k=j;k<row.length;k++) counts.add(row[i]+row[j]+row[k]);
  if(counts.size!==row.length*(row.length+1)*(row.length+2)/6) throw Error('input B3 invariant');
}

function add(m,k,n=1) {m.set(k,(m.get(k)||0)+n);}
function positiveGaps(row) {
  const out=new Set();
  for(let i=0;i<row.length;i++) for(let j=0;j<i;j++)out.add(row[i]-row[j]);
  return out;
}
function audit(row,T,W) {
  uniqueTriples(row);
  const D=positiveGaps(row), f=new Map(), centers=new Map(), U=new Set();
  for(let j=0;j<T.length;j++)for(let i=0;i<j;i++)U.add(T[i]+T[j]);
  if(U.size!==T.length*(T.length-1)/2)throw Error('Sidon');
  for(const u of U)for(const p of W)add(f,p+u);
  const support=[...f.keys()], D0=Math.max(...support)-Math.min(...support);
  const M=Math.max(...T)-Math.min(...T),K=Math.max(...f.values());
  const small=[...D].filter(d=>d<=D0);
  if((T.length-1)*small.length>2*(D0+M))throw Error('anchor packing');
  for(const h of row)for(const [s,v] of f) add(centers,h-s,v);
  let cross=0,corr=0,sq=0;
  for(const [q,B] of centers) {
    const num=support.reduce((a,s)=>a+(row.includes(q+s)?f.get(s)**2:0),0);
    cross+=B**2-num;
    if(q+Math.min(...W)>0) sq+=B*Math.max(0,B-K);
  }
  for(const d of small)for(const [s,v] of f)corr+=2*v*(f.get(s+d)||0);
  const f2=[...f.values()].reduce((a,b)=>a+b*b,0);
  if(cross!==corr||sq>corr||corr>2*small.length*f2)throw Error('weighted autocorrelation');
  const out=[];
  for(const b of [...new Set([K+1,K+2,2*K+1])]) {
    const bad=[...centers].filter(([q,z])=>q+Math.min(...W)>0&&z>=b).map(([q])=>q).sort((a,b)=>a-b);
    const k=Math.ceil(b/K),selected=[];
    for(const q of bad)if(!selected.length||q-selected.at(-1)>D0)selected.push(q);
    if(selected.length*k*(k-1)/2>small.length)throw Error('cluster charge');
    if(bad.some(q=>!selected.some(x=>x<=q&&q<=x+D0)))throw Error('cover');
    if(bad.length*b*(b-K)>sq)throw Error('exceptional tail mass');
    out.push({b,highSites:k,badCenters:bad.length,coverIntervals:selected.length});
  }
  return {width:W.length,span:D0,anchorCount:T.length,anchorSpan:M,oldSmallGaps:small.length,
    maxTemplateSize:K,positiveStopLoss:sq,bilateralCrossEnergy:cross,correlationEnergy:corr,
    doubledNormBound:2*small.length*f2,thresholdChecks:out};
}
function main() {
  const rows=[
    [0,1,4,26,38,83,126,300,393,546,769,1007,1297,1566,3313,3722,5090,5665,7016],
    [0,6,14,23,47,68,120,252,324,540,941,1556,2027,2723,3128,3746,4860,5586,6582,7826],
    [0,3,8,26,43,107,161,267,568,601,1071,1464,1810,2646,3333,3767,4543,5415,6610,7722]];
  const out=[];
  for(const row of rows)for(const T of [row.slice(0,4),row.slice(1,7),row.slice(8,14)]) {
    for(const W of [Array.from({length:80},(_,k)=>k+1),[-9,-4,0,3,11],[0],[1,4,5,33,64,75]])
      out.push(audit(row,T,W));
  }
  return out;
}
if(typeof process!=='undefined'&&process.argv)console.log(JSON.stringify(main(),null,2));