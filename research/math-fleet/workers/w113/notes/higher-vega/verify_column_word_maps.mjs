function heights(word,k,rotation){
  const last=[-1,-1,-1],assigned=[],slots=3*k-1;
  for(const raw of word){
    const c=(raw+rotation)%3,prev=last[(c+2)%3];
    const h=prev<0?c:Math.max(c,prev+1);
    if(h%3!==c)throw Error('bad phase');
    last[c]=Math.max(last[c],h);
    assigned.push(h);
  }
  return assigned.every(q=>q<slots)?assigned:null;
}

function checkWords(getHeights){let terms=0;const sample=Array(3).fill(0),counts={};
function contains(W,P){let i=0;for(const c of W)if(c===P[i])i++;return i===P.length;}
function check(w){for(let k=2;k<=4;k++)for(let rot=0;rot<3;rot++){
    const shortest=(2-rot+3)%3,pat=Array.from({length:3*k-2},(_,i)=>(shortest+i)%3);
    const a=getHeights(w,k,rot),has=contains(w,pat);if(!!a===has)throw Error('word criterion');
    if(a)for(let i=0;i<w.length;i++)for(let j=i+1;j<w.length;j++)if(w[j]===(w[i]+1)%3&&a[i]>=a[j])throw Error('lost edge');
    terms++;
  }if(w.length<9)for(let i=0;i<3;i++)check(w.concat([i]));}
check([]);const order=[0,3,6,1,4,7,2,5],rawLabels=[0,0,0,1,1,1,2,2];let accepts=0;
for(let M=0;M<256;M++){const w=order.filter(i=>M>>i&1).map(i=>rawLabels[i]);if([0,1,2].some(rot=>getHeights(w,2,rot)))accepts++;}
return{tested_criteria:terms,vega16_core_masks:256,vega16_analytic_core_masks:accepts,vega16_labelled_supports:accepts*256};}

const receipt=checkWords(heights);
if(receipt.tested_criteria!==265716||receipt.vega16_labelled_supports!==63488)throw Error("incomplete word census");
console.log(JSON.stringify(receipt));
