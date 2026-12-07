
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function holeFreeRows(n,ordinary,record){
  const full=(1<<n)-1,count=sizes(n),missing=n*(n-1)*(n-2)/6-ordinary.length;
  const domains=[],maxima=[];
  for(let vertex=0;vertex<n;vertex++){
    const conflicts=ordinary.filter(t=>t&(1<<vertex)).map(t=>t^(1<<vertex));
    const options=[],maximum=new Uint8Array(1<<n);
    for(let mask=0;mask<=full;mask++){
      if(!(mask&(1<<vertex))&&conflicts.every(pair=>(mask&pair)!==pair)){
        const forks=count[mask]*(count[mask]-1)/2;
        options.push({mask,forks});maximum[mask]=forks;
      }else{
        for(let bits=mask;bits;bits&=bits-1)maximum[mask]=Math.max(maximum[mask],maximum[mask^(bits&-bits)]);
      }
    }
    options.sort((a,b)=>b.forks-a.forks);
    domains.push(options);maxima.push(maximum);
  }
  const row=Array(n).fill(0),allowed=Array.from({length:n},(_,i)=>full^(1<<i));
  let nodes=0,assignments=0;
  function visit(undecided,forks){
    nodes++;
    if(!undecided){if(forks===missing){assignments++;record(row.slice());}return;}
    let cap=forks;
    for(let bits=undecided;bits;bits&=bits-1){const i=31-Math.clz32(bits&-bits);cap+=maxima[i][allowed[i]];}
    if(cap<missing)return;
    let vertex=-1,best=10000,ownFloor=0;
    for(let bits=undecided;bits;bits&=bits-1){
      const i=31-Math.clz32(bits&-bits),floor=missing-cap+maxima[i][allowed[i]];
      let compatible=0;
      for(const option of domains[i]){
        if(option.forks<floor)break;
        if(!(option.mask&~allowed[i])&&++compatible>=best)break;
      }
      if(compatible<best){vertex=i;best=compatible;ownFloor=floor;}
    }
    const rest=undecided^(1<<vertex);
    for(const option of domains[vertex]){
      if(option.forks<ownFloor)break;
      if(option.mask&~allowed[vertex])continue;
      row[vertex]=option.mask;const changed=[];
      for(let bits=option.mask&rest;bits;bits&=bits-1){
        const i=31-Math.clz32(bits&-bits);
        if(allowed[i]&(1<<vertex)){allowed[i]^=1<<vertex;changed.push(i);}
      }
      visit(rest,forks+option.forks);
      for(const i of changed)allowed[i]|=1<<vertex;
    }
  }
  visit(full,0);return {nodes,assignments};
}
function restoreTen(old,rows,stats){
  const n=9,full=511,count=sizes(n);
  const oldDegrees=Array.from({length:n},(_,v)=>old.filter(t=>t&(1<<v)).length);
  const inRow=Array.from({length:n},(_,v)=>rows.reduce((sum,r,j)=>sum|((r&(1<<v))?1<<j:0),0));
  const degreeSum=new Uint8Array(512);
  for(let mask=1;mask<=full;mask++){const b=mask&-mask,v=31-Math.clz32(b);degreeSum[mask]=degreeSum[mask^b]+count[rows[v]];}
  const oldVertices=old.map(vertices);
  for(let incoming=0;incoming<=full;incoming++){
    const already=degreeSum[incoming],wanted=16-already;
    if(wanted<0)continue;
    const covered=rows.map((r,v)=>(inRow[v]&incoming)|((incoming&(1<<v))?r:0));
    const base=oldDegrees.map((d,v)=>d+8-count[covered[v]]);
    for(let k=0;k<=9;k++){
      if(k*(k-1)/2!==wanted)continue;
      let required=0,optional=0,bad=false;
      for(let v=0;v<n;v++){
        const no=base[v]===20||base[v]===21;
        const reduced=base[v]-(k-1);
        const yes=!(incoming&(1<<v))&&(reduced===20||reduced===21);
        if(!no&&!yes){bad=true;break;}
        if(yes){if(no)optional|=1<<v;else required|=1<<v;}
      }
      if(bad||count[required]>k)continue;
      for(let subset=optional;;subset=(subset-1)&optional){
        const outgoing=required|subset;
        if(count[outgoing]===k){
          stats.finalDegreeChoices++;
          const degrees=base.map((d,v)=>d-((outgoing&(1<<v))?k-1:0));
          if(degrees.filter(d=>d===21).length!==1)throw Error("regular degree sum");
          let tetrahedron=false;
          for(const [a,b,c]of oldVertices){
            if((covered[a]&((1<<b)|(1<<c)))||(covered[b]&(1<<c)))continue;
            if(count[outgoing&((1<<a)|(1<<b)|(1<<c))]>=2)continue;
            tetrahedron=true;break;
          }
          if(!tetrahedron){
            const ordinary=old.slice();
            for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)
              if(!(covered[a]&(1<<b))&&!((outgoing&(1<<a))&&(outgoing&(1<<b))))ordinary.push((1<<a)|(1<<b)|512);
            return {ordinary,rows:rows.map((r,v)=>r|((incoming&(1<<v))?512:0)).concat([outgoing]),degrees:degrees.concat([20])};
          }
        }
        if(!subset)break;
      }
    }
  }
  return null;
}
function runEight(ordinary,index){
  const n=8,full=255,count=sizes(n),needed=47-ordinary.length,pairs=[];
  for(let m=0;m<=full;m++)if(count[m]===2)pairs.push(m);
  const allPairs=(1<<pairs.length)-1,inside=new Int32Array(256);
  for(let mask=0;mask<=full;mask++)for(let j=0;j<pairs.length;j++)if((mask&pairs[j])===pairs[j])inside[mask]|=1<<j;
  const vertexPairs=Array.from({length:8},(_,v)=>allPairs^inside[full^(1<<v)]);
  const oldDegree=Array.from({length:8},(_,v)=>ordinary.filter(t=>t&(1<<v)).length);
  const triangles=ordinary.map(t=>inside[t]);
  const stats={index,edges:ordinary.length,nodes:0,directions:0,firstForkChoices:0,firstK4Free:0,maxDeletion:0,finalDegreeChoices:0},witnesses=[];
  const rowStats=holeFreeRows(8,ordinary,rows=>{
    const incomingCovered=new Int32Array(256);
    for(let mask=1;mask<=255;mask++){
      const bit=mask&-mask,v=31-Math.clz32(bit);
      incomingCovered[mask]=incomingCovered[mask^bit]|(inside[rows[v]|bit]&vertexPairs[v]);
    }
    for(let incoming=0;incoming<=full;incoming++){
      const allowed=full^incoming;
      for(let outgoing=allowed;;outgoing=(outgoing-1)&allowed){
        const link=allPairs&~(inside[outgoing]|incomingCovered[incoming]);
        if(pop(link)===needed){
          stats.firstForkChoices++;
          if(!triangles.some(t=>(t&link)===t)){
            stats.firstK4Free++;
            if(oldDegree.every((d,v)=>d+pop(link&vertexPairs[v])>=needed)){
              stats.maxDeletion++;
              const child=ordinary.concat(pairs.flatMap((p,j)=>(link&(1<<j))?[p|256]:[]));
              const childRows=rows.map((r,v)=>r|((incoming&(1<<v))?256:0)).concat([outgoing]);
              const witness=restoreTen(child,childRows,stats);
              if(witness)witnesses.push({index,childRows,...witness});
            }
          }
        }
        if(!outgoing)break;
      }
    }
  });
  stats.nodes=rowStats.nodes;stats.directions=rowStats.assignments;
  return {stats,witnesses};
}

module.exports={runEight,holeFreeRows};
