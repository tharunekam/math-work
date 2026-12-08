'use strict';
// Exact finite-field linear algebra. Node >=18; all integer products here
// are below 2^53. Unknowns are the two coefficients of each occupied row
// and column; every original marked site imposes one real equality.
function power(a,n,p) {
  let r=1;
  while(n) {if(n&1)r=r*a%p; a=a*a%p; n>>=1;}
  return r;
}
function pop(n) {let v=0;for(;n;n&=n-1)v++;return v;}
function dimension(rows,Y,p) {
  const X=rows.length,activeX=[],activeY=[];
  let all=rows.reduce((v,w)=>v|w,0);
  for(let i=0;i<X;i++)if(rows[i])activeX.push(i);
  for(let j=0;j<Y;j++)if(all>>j&1)activeY.push(j);
  const count=2*(activeX.length+activeY.length),pivots=Array(count);
  let rank=0;
  for(let i=0;i<activeX.length;i++)for(let j=0;j<activeY.length;j++) {
    const xx=activeX[i],yy=activeY[j];
    if(!(rows[xx]>>yy&1))continue;
    const v=new Int32Array(count);
    // Distinct affine physical lifts, including a modular wrap.
    const x=(89+11*xx)%p,y=(73+17*yy)%p;
    v[2*i]=1;v[2*i+1]=y;
    v[2*(activeX.length+j)]=p-1;v[2*(activeX.length+j)+1]=(p-x)%p;
    for(let k=0;k<count;k++)if(v[k]) {
      const prior=pivots[k];
      if(prior) {const c=v[k];for(let l=k;l<count;l++)v[l]=(v[l]-c*prior[l]+p*p)%p;}
      else {const inv=power(v[k],p-2,p);for(let l=k;l<count;l++)v[l]=v[l]*inv%p;pivots[k]=v;rank++;break;}
    }
  }
  return count-rank;
}
function enumerate(X,Y,p,extra) {
  const minX=Math.floor(X/2)+extra,minY=Math.floor(Y/2)+extra;
  let choices=[];
  for(let m=0;m<(1<<Y);m++)if(m===0||pop(m)>=minY)choices.push(m);
  let row=Array(X).fill(0),col=Array(Y).fill(0);
  let tested=0,graphs=0,bad=0,hist={};
  function scan(i) {
    if(i===X) {
      tested++;
      if(!col.some(z=>z))return;
      if(col.some(z=>z!==0&&z<minX))return;
      graphs++;
      const d=dimension(row,Y,p);
      hist[d]=(hist[d]||0)+1;
      if(d!==4)bad++;
      return;
    }
    for(const mask of choices) {
      row[i]=mask;
      for(let j=0;j<Y;j++)col[j]+=mask>>j&1;
      // If a nonempty column cannot possibly reach its original floor,
      // its entire branch is discarded without any rank assumption.
      if(!col.some(z=>z>0&&z+X-i-1<minX))scan(i+1);
      for(let j=0;j<Y;j++)col[j]-=mask>>j&1;
    }
  }
  scan(0);
  if(extra===2 && bad)throw Error('finite strict-majority theorem failed');
  return {X,Y,p,minimumDegrees:[minX,minY],rowFamilies:choices.length**X,terminalFamiliesAfterSafePruning:tested,qualifyingNonemptyGraphs:graphs,coefficientSpaceDimensions:hist,graphsWithAdditionalAffineChoices:bad};
}
function sharp(L,p) {
  let rows=[];
  for(let i=0;i<L;i++) {
    let mask=0;
    for(let j=0;j<L;j++)if(i===j||((i<Math.floor(L/2))!==(j<Math.floor(L/2))))mask|=1<<j;
    rows.push(mask);
  }
  const d=dimension(rows,L,p);
  if(d<5)throw Error('sharp example did not have a genuinely new solution');
  return {L,p,minimumRowSize:Math.min(...rows.map(pop)),dimension:d};
}
function replay() {
  return {sharpThresholdExhaustive:[[3,5],[4,4],[4,6],[4,7],[5,5],[5,6],[6,6]].map(([x,y])=>enumerate(x,y,101,2)),
    oneBelowExhaustive:[[3,3],[3,4],[4,4]].map(([x,y])=>enumerate(x,y,101,1)),
    prescribedSharpFamily:Array.from({length:11},(_,k)=>sharp(k+4,103)),
    scope:'All admitted row-mask families at the listed sizes; safe pruning uses only the exact remaining-column capacity. Nullities are ranks over F_101 or F_103. The proof handles arbitrary primes, sizes and dimensions.'};
}
const result=replay();
if(typeof module!=='undefined' && require.main===module)process.stdout.write(JSON.stringify(result,null,2)+'\n');
