/** Enumerate all exact even supports and color the compatibility graph on odd sites. */
export function evenFibres(fixedValues) {
  const out=[],byLast=Array.from({length:45},()=>[]);
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++)byLast[a+3*d].push([a,a+d,a+2*d]);
  for(const fixed of fixedValues){
    const occupied=Array.from({length:45},(_,i)=>i<23?((fixed>>>i)&1):0),rows=[];
    const population=occupied.reduce((n,x)=>n+x,0);
    if(population!==14)throw Error('expected fourteen fixed even sites');
    function visit(i,w,k){
      if(i===45){rows.push([w,k]);return;}
      visit(i+1,w,k);
      if(byLast[i].some(line=>line.every(j=>occupied[j])))return;
      occupied[i]=1;visit(i+1,w+2**i,k+1);occupied[i]=0;
    }
    visit(23,fixed,population);out.push({fixed,rows});
  }
  return out;
}
export function oddCliques(groups,target){
  const bit=Array.from({length:45},(_,i)=>1n<<BigInt(i)),full=(1n<<45n)-1n;
  const id=new Map(bit.map((b,i)=>[b,i])),mixed=[],oddRules=bit.map(()=>[]);
  for(let d=1;3*d<90;d+=2)for(let a=0;a+3*d<90;a++){
    const four=[a,a+d,a+2*d,a+3*d],even=four.filter(i=>i%2===0).map(i=>i/2),odd=four.filter(i=>i%2===1).map(i=>(i-1)/2);
    mixed.push([...even,...odd]);
  }
  for(let d=1;3*d<45;d++)for(let a=0;a+3*d<45;a++){
    const line=[a,a+d,a+2*d,a+3*d];
    for(const i of line)oddRules[i].push(line.filter(j=>j!==i).reduce((w,j)=>w|bit[j],0n));
  }
  const all=[];
  for(const g of groups){
    let nodes=0;const answers=[];
    for(const [value,k] of g.rows){
      const fixed=BigInt(value),chosen=bit.map(b=>(b&fixed)!==0n);
      const adj=bit.map(b=>full^b);
      for(const [x,y,u,v] of mixed)if(chosen[x]&&chosen[y]){adj[u]&=~bit[v];adj[v]&=~bit[u];}
      function visit(domain,w,need){
        nodes++;
        if(!need){
          let physical=0n;
          for(let j=0;j<45;j++){if(chosen[j])physical|=1n<<BigInt(2*j);if(bit[j]&w)physical|=1n<<BigInt(2*j+1);}
          answers.push(physical.toString());return;
        }
        const order=[],bound=[];let remaining=domain,colors=0;
        while(remaining){
          colors++;let independent=remaining;
          while(independent){
            const low=independent&-independent,v=id.get(low);
            order.push(v);bound.push(colors);remaining^=low;independent=(independent^low)&~adj[v];
          }
        }
        for(let i=order.length-1;i>=0;i--){
          if(bound[i]<need)return;
          const v=order[i];domain^=bit[v];
          if(oddRules[v].every(edge=>(w&edge)!==edge))visit(domain&adj[v],w|bit[v],need-1);
        }
      }
      visit(full,0n,target-k);
    }
    answers.sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);
    if(new Set(answers).size!==answers.length)throw Error('duplicate board');
    all.push({parity_profile:g.fixed,even_words:g.rows.length,nodes,answers});
  }
  return all;
}