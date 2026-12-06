function patternClass(D){if(D.length<2||D[0]!==0||D.some((v,i)=>!Number.isSafeInteger(v)||v<0||(i&&v<=D[i-1])))throw Error("expected distinct offsets normalized at zero");const B=BigInt(D.at(-1)),F=[0n,1n];const fill=n=>{while(F.length<=n)F.push(F.at(-1)+F.at(-2))};let K=6;fill(K);while(F[K-3]<=B)fill(++K);fill(2*K+3);
 const ordinary=F.slice(2,2*K+2),S=[0n,...ordinary],Q=ordinary.map(f=>f*f),offsets=D.map(BigInt);
 function translations(seq){const set=new Set(seq);return seq.filter(c=>offsets.every(d=>set.has(c+d))).map(String)}
 const oe=translations(S),sq=translations(Q);
 const shifts=new Set();for(let s=2;s<=2*K;s++)for(let t=2;t<=K;t++)if((F[s]|F[t])&1n)shifts.add(F[s]+F[t]**2n);
 const rect=[...shifts].filter(h=>offsets.every(d=>shifts.has(h+d))).sort((a,b)=>a<b?-1:1).map(String);
 return {D,K,ordinary_template:oe,square_template:sq,rectangle_translations:rect,kind:oe.length||sq.length?"recurrent":rect.length?"finite":"absent"};
}
const census={},results=new Map(); let firstAbsentTriple=null,firstAbsentQuad=null,firstFinitePair=null;
for(let B=1;B<=13;B++)for(let m=0;m<2**(B-1);m++){
  const D=[0,...Array.from({length:B-1},(_,i)=>i+1).filter(i=>m&(1<<(i-1))),B];
  const z=patternClass(D);results.set(D.join(','),z);
  census[D.length]??={recurrent:0,finite:0,absent:0};census[D.length][z.kind]++;
}
for(let B=1;B<=17;B++){
  const p=patternClass([0,B]);if(!firstFinitePair&&p.kind==='finite')firstFinitePair=p;
  for(let i=1;i<B;i++){
    const d=patternClass([0,i,B]);if(!firstAbsentTriple&&d.kind==='absent')firstAbsentTriple=d;
    for(let j=i+1;j<B;j++){const h=patternClass([0,i,j,B]);if(!firstAbsentQuad&&h.kind==='absent')firstAbsentQuad=h;}
  }
}
const eleven=[...results.values()].filter(z=>z.D.length===11&&z.kind==='finite');
const seven=[...results.values()].filter(z=>z.D.length===7&&z.kind==='recurrent');
console.log(JSON.stringify({census,firstFinitePair,firstAbsentTriple,firstAbsentQuad,eleven,seven}));
