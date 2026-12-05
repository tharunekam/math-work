function audit(){
  const out={families:0,properSubsetChecks:0,sideSelectionChecks:0,minimal:0,oldFilterFalsePositives:0,tightComponentCases:0,contractedChecks:0,contractedMinimal:0,firstStrict:null,passed:true};
  const pc=m=>{let k=0;while(m){m&=m-1;k++;}return k};
  function check(n,F){
    const all=(1<<n)-1,k=F.length,labels=(1<<k)-1;
    out.families++;
    let direct=true;
    for(let v=0;v<all;v++){
      let active=0;
      for(const sides of F)if(sides.every(s=>s&v))active++;
      out.properSubsetChecks++;
      if(active<pc(v))direct=false;
    }
    let side=true,full=true;
    for(let j=1;j<=labels;j++){
      let union=0;
      const chosen=[];
      for(let c=0;c<k;c++)if(j>>c&1){chosen.push(F[c]);for(const s of F[c])union|=s}
      if(pc(union)<=pc(j))full=false;
      function rec(i,t){if(i===chosen.length){out.sideSelectionChecks++;if(pc(t)<=pc(j))side=false;return}for(const s of chosen[i])rec(i+1,t|s)}
      rec(0,0);
    }
    if(direct!==side)throw Error("side criterion mismatch");
    if(direct)out.minimal++;
    const A=F.filter(s=>s.length===1),B=F.filter(s=>s.length===2);
    let acover=0;for(const s of A)acover|=s[0];
    const robust=F.every(s=>s.every(t=>pc(t)>=2))&&(n===1||acover===all);
    if(full&&robust&&!direct){out.oldFilterFalsePositives++;if(!out.firstStrict)out.firstStrict={n,F}}
    const comps=[];
    let rest=all;
    while(rest){
      let c=rest&-rest,prev=0;
      while(c!==prev){prev=c;for(const [s] of A)if(c&s)c|=s}
      comps.push(c);rest&=~c;
    }
    const internal=A.every(([s])=>comps.some(c=>(s&c)===s));
    const tight=internal&&comps.every(c=>A.filter(([s])=>s&c).length===pc(c)-1);
    let internalHall=true;
    for(let j=1;j<(1<<A.length);j++){
      let u=0;for(let i=0;i<A.length;i++)if(j>>i&1)u|=A[i][0];
      if(pc(u)<=pc(j))internalHall=false;
    }
    if(tight&&internalHall){
      out.tightComponentCases++;
      if(comps.length!==B.length+1)throw Error("component count");
      const BF=B.map(sides=>sides.map(s=>comps.reduce((m,c,i)=>m|((s&c)?1<<i:0),0)));
      let contract=true;
      for(let j=1;j<(1<<BF.length);j++){
        const chosen=BF.filter((_,i)=>j>>i&1);
        function rec(i,t){if(i===chosen.length){out.contractedChecks++;if(pc(t)<=pc(j))contract=false;return}for(const s of chosen[i])rec(i+1,t|s)}
        rec(0,0)
      }
      if(contract!==direct)throw Error("contraction mismatch");
      if(contract)out.contractedMinimal++;
    }
  }
  function options(n){const z=[];for(let a=1;a<(1<<n);a++){z.push([a]);for(let b=a+1;b<(1<<n);b++)if(!(a&b))z.push([a,b])}return z}
  for(let n=1;n<=4;n++){
    const z=options(n);
    function rec(F){if(F.length===n-1){check(n,F);return}for(const x of z)rec([...F,x])}
    rec([])
  }
  let seed=20261205;
  function rnd(m){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%m}
  for(let n=5;n<=7;n++){const z=options(n);for(let i=0;i<1000;i++)check(n,Array.from({length:n-1},()=>z[rnd(z.length)]))}
  check(4,[[3],[12],[3,12]]);
  return out
}
console.log(JSON.stringify(audit(), null, 2))
