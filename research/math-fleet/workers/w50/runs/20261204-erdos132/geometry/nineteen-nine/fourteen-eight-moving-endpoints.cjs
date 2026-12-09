'use strict';
const {anchor,observerRows}=require('./moving-spectrum-slices.cjs');
const {classifier}=require('./moving-octad-observers.cjs');
const {fourOutsiders}=require('./fourteen-eight-endpoint-fields.cjs');
const {gradeField}=require('./ten-core-seven-to-nineteen-nine.cjs');

function movingEndpoints(rankWord,first=0,last=7){
  if(!/^[1-8]{45}$/.test(rankWord)||new Set(rankWord).size!==8)throw Error('eight endpoint ranks required');
  const w=Array.from(rankWord,c=>Number(c)-1),state=anchor(w,8);
  if(state.q!==8||state.cell.coeff.length!==8)throw Error('incorrect ambient palette');
  const order=[0,2,4,6,8,1,3,5,7,9];
  const result={rankWord,first,last,order,base:[state.cell.source,state.cell.target],finite:[],generic:[],nodes:Array(11).fill(0),leaves:{}};
  const evaluate=classifier(state.cell,w,null,result,rec=>{
    const extension=fourOutsiders(w,rec);
    return extension.possible?{extension,final:gradeField(w,rec,0)}:{extension};
  });
  const spokes=[],counts=Array(7).fill(0),least=Array.from({length:10},(_,omit)=>{
    let have=0;for(let i=0;i<10;i++)if(i!==omit)for(let j=i+1;j<10;j++)if(j!==omit)have|=1<<state.A[i][j];
    return 255^have;
  });
  function leaf(k){result.leaves[k]=(result.leaves[k]||0)+1;}
  function visit(depth){
    result.nodes[depth]++;
    if(depth>=3){
      const r=evaluate(observerRows(state,order.slice(0,depth),spokes));
      if(r.empty){leaf('zero');return;}if(r.finite!==undefined){leaf('finite');return;}
      if(depth===10){
        const word=Array(10);for(let j=0;j<10;j++)word[order[j]]=spokes[j];
        for(let omit=0;omit<10;omit++){let mask=0;for(let j=0;j<10;j++)if(j!==omit)mask|=1<<word[j];
          if(least[omit]&~mask){leaf('ten-site-palette');return;}}
        result.generic.push(word.join(''));leaf('generic');return;
      }
    }
    const low=depth?0:first,high=depth?7:last;
    for(let c=low;c<high;c++){
      if(counts[c]===6)continue;counts[c]++;spokes.push(c);
      visit(depth+1);spokes.pop();counts[c]--;
    }
  }
  visit(0);
  return result;
}
module.exports={movingEndpoints};
if(require.main===module)console.log(JSON.stringify(movingEndpoints(process.argv[2],Number(process.argv[3]||0),Number(process.argv[4]||7))));
