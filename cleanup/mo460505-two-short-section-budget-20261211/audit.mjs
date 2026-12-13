function verify(){
  let feasibleRows=0,maxW=[-1,-1],boundary=[];
  for(let delta=0;delta<=1;delta++){
    let minP=Infinity,minF=Infinity,rows=0;
    for(let W=0;W<=24;W++){
      let M=108-W,E=107-3*W+delta,G=4*E-2*M;
      for(let P=0;P<=Math.min(110,M);P++){
        let A=M-P;
        for(let B=0;B<=2*P;B++){
          let Z=G-A-B;
          if(Z<0||Z>110-P)continue;
          if(W>21)throw Error("weight bound");
          maxW[delta]=Math.max(maxW[delta],W);feasibleRows++;
          if(W===21){
            let F=P-A-B;
            if(P<85-4*delta||F<83-8*delta)throw Error("deficit bound");
            minP=Math.min(minP,P);minF=Math.min(minF,F);rows++;
          }
        }
      }
    }
    boundary.push({delta,rows,minP,minF});
  }
  let pointPairs=0,orientedIntersections=0,transversals=0;
  const pts=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]);
  for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){
    const [a,b]=pts[i],[c,d]=pts[j];
    if(a===c||b===d)continue;
    pointPairs++;
    for(const p of [[c,b],[a,d]]){
      if((p[0]===a&&p[1]===b)||(p[0]===c&&p[1]===d))throw Error("intersection equals endpoint");
      orientedIntersections++;
    }
    for(let k=j+1;k<9;k++){
      const [e,f]=pts[k];
      if(e===a||e===c||f===b||f===d)continue;
      transversals++;
      if((a+c+e)%3!==0||(b+d+f)%3!==0)throw Error("non-collinear transversal");
    }
  }
  if(maxW.some(w=>w!==21)||pointPairs!==18||orientedIntersections!==36||transversals!==6)throw Error("unexpected result");
  return {feasibleRows,maxW,boundary,pointPairs,orientedIntersections,transversals};
}
console.log(JSON.stringify(verify(),null,2));
