'use strict';
function strengthen(core,pureSource) {
 const E=core.eng;
 function once(s,from,to){if(s.split(from).length!==2)throw Error('unexpected kernel '+from);return s.replace(from,to);}
 return {...core,eng:{...E,assemble(n,A,d){const K=E.assemble(n,A,d);
 for(const sources of [K.std,K.advanced]){
 sources['pure-odd-direction.js']=pureSource;
 const top='medium-primitive-54.js',tail='signed-finite-angular.js',call='power(finiteF,2),eig.low,traceC,add(signedOp,varV))';
 sources[top]=once(sources[top],call,call.slice(0,-1)+',rowSquare)');
 let t=once(sources[tail],'traceNorm,negativeOp){','traceNorm,negativeOp,rowSquare){');
 const a=t.indexOf('  let total=0n;\n  for(let k=r+1;k<=N;k++){'),b=t.indexOf('  return up(q(total,W));',a);
 if(a<0||b<0)throw Error('missing aggregate tail');
 const newBody=`  const pure=require('./pure-odd-direction').pureOddDirection(N,leading,rowSquare,W);
  let total=0n;
  for(let k=r+1;k<=N;k++){
    const p=pure[k],degree=BigInt(data.squaredMillionths[k]);
    const ub=v=>ceil(degree*v,1000000n);
    const at=(v,mark)=>{
      const gross=ub(v);if(gross<p)throw Error('single coordinate exceeds aggregate');
      return ceil((gross-p)*W,mark)-p;
    };
    let best=at(unmarked[k],W);
    for(let j=1;j<marks.length;j++){
      const rest=at(restMarked[j-1][k],marks[j]);if(rest<best)best=rest;
      if(k%2===0){const neg=at(negativeMarked[j-1][k],marks[j]);if(neg<best)best=neg;}
    }
    total+=best;
  }
`;
 t=t.slice(0,a)+newBody+t.slice(b).replace('return up(q(total,W))','return up(q(total<0n?0n:total,W))');sources[tail]=t;
 }return K;}}};
}
module.exports={strengthen};