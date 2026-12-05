"use strict";

// node central_idempotent_programs.js
function replayCentralMonoid() {
  // Two D8 layers at counts 0 and 1, then a C2 group ideal at every count >=2.
  // Reflection parity is the quotient homomorphism D8 -> C2.
  const M=18, elements=Array.from({length:M},(_,i)=>i),one=0;
  const layer=x=> x>=16?2:Math.floor(x/8);
  const parity=x=> x>=16?x-16:(x%8)>>2;
  function mul(x,y){
    const k=layer(x)+layer(y);
    if(k>=2)return 16+(parity(x)^parity(y));
    const g=x%8,h=y%8;
    return 8*k+(((g&3)+((g&4)?-(h&3):(h&3))+4)&3)+((g^h)&4);
  }
  function insist(v,name){if(!v)throw Error(name);}
  for(const x of elements)for(const y of elements)for(const z of elements)
    insist(mul(mul(x,y),z)===mul(x,mul(y,z)),"associativity");
  const E=elements.filter(x=>mul(x,x)===x);
  for(const e of E)for(const x of elements)insist(mul(e,x)===mul(x,e),"centrality");
  const support=elements.map(x=>{
    let y=x;
    for(let k=1;k<=2*M;k++){if(E.includes(y))return y;y=mul(y,x);}
    throw Error("missing idempotent power");
  });
  for(const x of elements)for(const y of elements)
    insist(support[mul(x,y)]===mul(support[x],support[y]),"support morphism");
  function run(word) {
    const counts=elements.map(()=>0);for(const x of word)counts[x]++;
    const frequent=elements.filter(x=>counts[x]>=M);
    const f=frequent.reduce((z,x)=>mul(z,support[x]),one);
    const w=word.reduce(mul,one);
    insist(mul(f,w)===w,"frequent projection");
    const rare=word.filter(x=>counts[x]<M).length;
    insist(rare<=M*(M-1),"rare count");
    const segments=[];let group=f;
    for(const x of word){
      const y=mul(f,x);
      if(counts[x]>=M){
        insist(support[y]===f && elements.some(t=>mul(y,t)===f && mul(t,y)===f),"local unit");
        group=mul(group,y);
      }else{segments.push(group,y);group=f;}
    }
    segments.push(group);
    insist(segments.reduce(mul,f)===w,"ordered recovery");
    return [f,rare,frequent.length];
  }
  const alphabet=[0,1,4,8,12,17],checked={short_words:0,all_length_thresholds:0,
    long_words:0,mixed_program_inputs:0,unit_support:0,proper_support:0,with_rare_and_frequent:0};
  function verify(w,key){
    const [f,n,k]=run(w);checked[key]++;
    checked[f===one?"unit_support":"proper_support"]++;
    if(n>0 && k>0)checked.with_rare_and_frequent++;
  }
  let words=[[]];
  for(let len=0;len<=5;len++){
    for(const w of words)verify(w,"short_words");
    if(len<5)words=words.flatMap(w=>alphabet.map(x=>[...w,x]));
  }
  for(const a of elements)for(const b of elements)for(const t of [M-1,M,M+1]){
    const w=[];for(let j=0;j<t;j++)w.push(a,b);
    verify(w,"all_length_thresholds");
  }
  let seed=0x58ce171d;
  function rnd(){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return seed>>>0;}
  for(let j=0;j<1024;j++){
    const types=Array.from({length:1+rnd()%M},()=>rnd()%M);
    const w=Array.from({length:18+rnd()%500},()=>types[rnd()%types.length]);
    verify(w,"long_words");
  }
  // Repeated local tests. Independently compile conditional group segments by
  // the at-least-k prefix predicates, using distinct tuples of test types.
  for(let p=0;p<16;p++){
    const types=Array.from({length:5},()=>({i:rnd()%4,a:rnd()%M,b:rnd()%M}));
    const ids=Array.from({length:54+rnd()%18},()=>rnd()%types.length);
    for(let x=0;x<16;x++){
      const value=types.map(t=>(x & (1<<t.i))?t.b:t.a);
      const w=ids.map(k=>value[k]);verify(w,"mixed_program_inputs");
      for(const allowed of [[0,1,4,8,12,17],[1,8],[2,3,9,16]]){
        let direct=0;
        const witnesses=[new Set([""]),new Set(),new Set(),new Set()];
        for(const id of ids){
          for(let k=3;k>=1;k--)for(const tuple of witnesses[k-1])witnesses[k].add(tuple+id);
          if(allowed.includes(value[id]))direct++;
          for(let k=1;k<=3;k++){
            const predicate=[...witnesses[k]].some(tuple=>[...tuple].every(q=>allowed.includes(value[Number(q)])));
            insist(predicate===(direct>=k),"type-deduplicated prefix predicate");
          }
        }
      }
    }
  }
  return {order:M,idempotents:E,group_sizes:E.map(e=>elements.filter(x=>mul(x,e)===x && support[x]===e).length),
    associativity_triples:M**3,support_pairs:M*M,...checked};
}

console.log(JSON.stringify(replayCentralMonoid(),null,2));
