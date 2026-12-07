import {realCyclotomic} from "./polygon-shared.mjs";

export function certify() {
  const f=realCyclotomic(7);
  const {mul,add,sub,ct}=f;
  const sq=x=>mul(x,x);
  const neg=x=>sub([],x);
  const same=(x,y)=>x.toString()===y.toString();
  const one=[1], T=[0,1];
  const O=Array.from({length:7},(_,i)=>sub([2],ct(i+1)));
  const bankE=Array.from({length:8},(_,i)=>ct(i));
  const u=sub(T,one), v=sub(sub(sq(T),T),one);
  const bankH=[one,u,v,[],neg(v),neg(u),[-1]];
  // Vertex coefficients are unscaled. At an edge-axis c_i = H*w_i,
  // where H=2cos(pi/14) and H^2=2+T. The division-free test is cubic.
  const cases=[];
  for(const [name,bank,h2] of [["vertex",bankE,[1]],["edge",bankH,add([2],T)]]) {
    let tests=0, solutions=0, maximum=0, units=0;
    const distinct=new Map();
    for(let i=0;i<bank.length;i++) for(let j=0;j<i;j++) {
      const dy=sub(bank[j],bank[i]);
      if(!dy.length)throw Error("coefficient collision");
      for(let a=0;a<O.length;a++) for(let c=0;c<O.length;c++) if(a!==c) {
        const x=sub(O[a],O[c]), y2=mul(h2,sq(dy));
        // b=x/(H dy); in the vertex case H=1.
        const zero=(w,l)=>!add(sub(sq(x),mul(mul(mul(h2,w),dy),x)),
                                 mul(sub(one,l),y2)).length;
        tests++;
        if(!zero(bank[i],O[a]))continue;
        if(!zero(bank[j],O[c]))throw Error("invalid difference interpolation");
        if(same(sq(x),y2)){units++;continue}
        solutions++;
        let hits=bank.filter(w=>O.some(l=>zero(w,l))).length;
        if(hits<2)throw Error("lost one of the pins");
        maximum=Math.max(maximum,hits);
        const proj=f.quotient(x,dy);
        distinct.set(JSON.stringify(proj),{projectiveScalar:proj,hits});
      }
    }
    if(name==="vertex"&&maximum!==2 || name==="edge"&&solutions!==0)
      throw Error("unexpected nonunit old-spoke coincidence");
    cases.push({name,tests,unitDoubleMatches:units,nonunitDoubleMatches:solutions,
      nonunitScalars:distinct.size,maximumWhenAtLeastTwo:maximum,
      witnesses:[...distinct.values()]});
  }
  const ratios=new Set();
  for(let i=0;i<7;i++) for(let j=0;j<7;j++) if(i!==j)
    ratios.add(JSON.stringify(f.quotient(O[i],O[j])));
  if(ratios.size!==42)throw Error("repeated nonidentity quotient of core chords");
  return {field:f.P,old:O,vertexCoefficients:bankE,edgeDividedCoefficients:bankH,
          edgeCommonCoefficientSquared:add([2],T),cases,distinctOffdiagonalRatios:ratios.size};
}

console.log(JSON.stringify(certify(),null,2));
