function check() {
  const comb=(n,k)=>{const out=[];function rec(a,i){if(a.length===k){out.push(a);return;}for(let j=i;j<n;j++)rec([...a,j],j+1);}rec([],0);return out;};
  const triples=comb(6,3), pairs=comb(4,2), indices=comb(6,4);
  const pkey=p=>p.join(',');
  const subpairs=t=>[[t[0],t[1]],[t[0],t[2]],[t[1],t[2]]];
  const chambers=(t,e)=>subpairs(t).map(p=>({p,e,k:pkey(p)+'|'+pkey(e)}));
  const rows=c=>c.e.map(x=>pkey(c.p)+'|'+x);
  const records=triples.flatMap(t=>pairs.map(e=>({t,e,c:chambers(t,e)})));
  let checked=0, B5=0, B6=0, feasibleB5=0, feasibleB6=0, b6Complete=0, counterexamples=0;
  for(let i=0;i<records.length;i++)for(let j=i+1;j<records.length;j++){
    const a=records[i],b=records[j], all=[...a.c,...b.c];
    const map=new Map();for(const c of all){let m=map.get(c.k);if(m)m.count++;else map.set(c.k,{...c,count:1});}
    const cs=[...map.values()];if(cs.length!==5&&cs.length!==6)continue;
    checked++;if(cs.length===5)B5++;else B6++;
    const required=new Set(cs.filter(c=>c.count===1).flatMap(rows));
    const shared=cs.filter(c=>c.count===2);
    const choices=shared.length===0?[[]]:rows(shared[0]).map(r=>[r]);
    for(const choice of choices){
      const R=new Set([...required,...choice]);
      const J=new Set([...a.t,...b.t]);
      for(const I of indices){
        if(R.size>11)continue;
        if(I.some(x=>!J.has(x))&&R.size+4>11)continue;
        if(cs.length===5){
          feasibleB5++;
          if(R.size<9||J.size!==4||I.some(x=>!J.has(x))||pkey(a.e)!==pkey(b.e))counterexamples++;
        }else{
          feasibleB6++;
          const common=a.e.filter(x=>b.e.includes(x));
          if(R.size!==11||common.length!==1||J.size!==4||I.some(x=>!J.has(x))){counterexamples++;continue;}
          const x=common[0], forcedIndices=new Set();
          for(const r of R){const [p,label]=r.split('|');if(Number(label)!==x)continue;
            if(cs.filter(c=>rows(c).includes(r)).length===1)for(const v of p.split(','))forcedIndices.add(Number(v));
          }
          if(I.every(v=>forcedIndices.has(v)))b6Complete++;else counterexamples++;
        }
      }
    }
  }
  if(counterexamples!==0)throw Error('local counterexample '+counterexamples);
  return {checked,B5,B6,feasibleB5,feasibleB6,b6Complete,counterexamples};
}
console.log(JSON.stringify(check(),null,2));
