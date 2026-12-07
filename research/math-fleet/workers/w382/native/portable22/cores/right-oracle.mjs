/** Decide whether a fixed subset of the left half admits nineteen points on the right. */
export function rightOracle(){
  const bit=Array.from({length:45},(_,i)=>1n<<BigInt(i)),full=(1n<<45n)-1n;
  const index=new Map(bit.map((b,i)=>[b,i])), crossing=[];
  const pureRight=[];
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
    let l=0n,r=0n;
    for(let k=0;k<4;k++){const x=a+k*d;if(x<45)l|=bit[x];else r|=bit[x-45];}
    if(r&&l)crossing.push([l,r]);else if(r)pureRight.push(r);
  }
  const pop=w=>{let n=0;for(;w;w&=w-1n)n++;return n;};
  return function check(value,goal=19){
    const fixed=BigInt(value), edges=pureRight.slice();
    for(const [l,r] of crossing)if((fixed&l)===l)edges.push(r);
    let banned=0n;
    for(const e of edges)if(!(e&(e-1n)))banned|=e;
    const can=full^banned;
    const cons=[...new Set(edges.filter(e=>!(e&banned)))].sort((a,b)=>pop(a)-pop(b));
    const essential=[];for(const e of cons)if(!essential.some(f=>(e&f)===f))essential.push(e);
    let nodes=0;
    function search(yes,domain,need,clauses){
      nodes++;if(clauses.some(e=>e===0n))return null;if(need<=0)return yes;
      let forced=0n;for(const e of clauses){if(!e)return null;if(!(e&(e-1n)))forced|=e;}
      if(forced){domain&=~forced;clauses=clauses.filter(e=>!(e&forced));}
      const n=pop(domain);if(n<need)return null;
      if(!clauses.length){let z=domain;for(let j=0;j<need;j++){yes|=z&-z;z&=z-1n;}return yes;}
      let spare=n-need,disjoint=0n;const scores=new Uint16Array(45);
      for(const e of clauses){
        if(!(disjoint&e)){disjoint|=e;if(--spare<0)return null;}
        const k=pop(e);for(let w=e;w;w&=w-1n)scores[index.get(w&-w)]+=(k===2?16:k===3?4:1);
      }
      let pick=0n,score=-1;for(let w=domain;w;w&=w-1n){const b=w&-w;const s=scores[index.get(b)];if(s>score){score=s;pick=b;}}
      const include=search(yes|pick,domain^pick,need-1,clauses.map(e=>e&~pick));if(include!==null)return include;
      return search(yes,domain^pick,need,clauses.filter(e=>!(e&pick)));
    }
    const word=search(0n,can,goal,essential);
    return {nodes,word:word===null?null:word.toString()};
  };
}