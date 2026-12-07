
function pop(value){let count=0;for(;value;value&=value-1)count++;return count;}
function vertices(mask){const out=[];for(;mask;mask&=mask-1)out.push(31-Math.clz32(mask&-mask));return out;}
function sizes(n){const count=new Uint8Array(1<<n);for(let mask=1;mask<count.length;mask++)count[mask]=1+count[mask&(mask-1)];return count;}
function boundedRows(n,ordinary,holeCount,record){
  const full=(1<<n)-1,count=sizes(n),missing=n*(n-1)*(n-2)/6-ordinary.length-holeCount;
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

function tables(n){
  const pairs=[],full=(1<<n)-1;
  for(let m=0;m<=full;m++)if(pop(m)===2)pairs.push(m);
  const low=new Int32Array(full+1),high=new Int32Array(full+1);
  for(let mask=0;mask<=full;mask++)for(let i=0;i<pairs.length;i++)if((mask&pairs[i])===pairs[i]){
    if(i<26)low[mask]|=1<<i;else high[mask]|=1<<(i-26);
  }
  const byLow=Array.from({length:n},(_,i)=>low[full]^low[full^(1<<i)]);
  const byHigh=Array.from({length:n},(_,i)=>high[full]^high[full^(1<<i)]);
  return {n,pairs,full,low,high,byLow,byHigh,allLow:low[full],allHigh:high[full],count:sizes(n)};
}
function missingHoles(n,ordinary,rows){
  const set=new Set(ordinary),holes=[];
  for(let mask=0;mask<(1<<n);mask++)if(pop(mask)===3){
    let forks=0;for(let bits=mask;bits;bits&=bits-1){
      const bit=bits&-bits,v=31-Math.clz32(bit),other=mask^bit;if((rows[v]&other)===other)forks++;
    }
    if(forks>1||(forks&&set.has(mask)))throw Error("invalid ordinary orientation");
    if(!forks&&!set.has(mask))holes.push(mask);
  }
  return holes;
}
function extend(table,ordinary,rows,oldHoles,target,newHoles,degreeCheck,record,stats){
  const {n,pairs,full,low,high,byLow,byHigh,allLow,allHigh,count}=table;
  const triangleMasks=ordinary.map(t=>[low[t],high[t]]);
  const incomingLow=new Int32Array(full+1),incomingHigh=new Int32Array(full+1),incomingForks=new Int16Array(full+1);
  for(let mask=1;mask<=full;mask++){
    const bit=mask&-mask,v=31-Math.clz32(bit),rest=mask^bit;
    incomingForks[mask]=incomingForks[rest]+count[rows[v]];
    incomingLow[mask]=incomingLow[rest]|(low[rows[v]|bit]&byLow[v]);
    incomingHigh[mask]=incomingHigh[rest]|(high[rows[v]|bit]&byHigh[v]);
  }
  const newForks=pairs.length-(target-ordinary.length)-newHoles;
  for(let outgoing=0;outgoing<=full;outgoing++){
    const left=full^outgoing,k=count[outgoing],star=k*(k-1)/2;
    if(star>newForks)continue;
    for(let incoming=left;;incoming=(incoming-1)&left){
      if(star+incomingForks[incoming]===newForks){
        stats.forkChoices++;
        const linkL=allLow&~(low[outgoing]|incomingLow[incoming]),linkH=allHigh&~(high[outgoing]|incomingHigh[incoming]);
        let hitL=linkL,hitH=linkH,hasTriangle=false;
        for(const [a,b]of triangleMasks){
          if((linkL&a)!==a||(linkH&b)!==b)continue;
          hasTriangle=true;
          if(newHoles===0){hitL=0;hitH=0;break;}
          hitL&=a;hitH&=b;if(!(hitL||hitH))break;
        }
        function accept(l,h,holePair){
          stats.k4Free++;
          if(degreeCheck&&!degreeCheck(l,h,holePair))return;
          stats.degreeCompatible++;
          const childRows=rows.map((r,i)=>r|((incoming&(1<<i))?(1<<n):0)).concat([outgoing]);
          const child=ordinary.concat(pairs.flatMap((pair,i)=>(i<26?l&(1<<i):h&(1<<(i-26)))?[pair|(1<<n)]:[]));
          if(child.length!==target)throw Error("edge count");
          record({ordinary:child,rows:childRows,holes:holePair?oldHoles.concat([holePair|(1<<n)]):oldHoles.slice()});
        }
        if(newHoles===0){
          if(!hasTriangle)accept(linkL,linkH,0);
        }else{
          if(newHoles!==1)throw Error("unsupported new hole count");
          for(let bits=hitL;bits;bits&=bits-1){const bit=bits&-bits;accept(linkL^bit,linkH,pairs[31-Math.clz32(bit)]);}
          for(let bits=hitH;bits;bits&=bits-1){const bit=bits&-bits;accept(linkL,linkH^bit,pairs[26+31-Math.clz32(bit)]);}
        }
      }
      if(!incoming)break;
    }
  }
}
function triples(n){const out=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)out.push((1<<i)|(1<<j)|(1<<k));return out;}
function words(text){const ts=triples(11);return text.trim().split(/\s+/).map(w=>{if(w.length!==ts.length)throw Error("length");return ts.filter((t,k)=>w[k]==="1");});}
function allHoles(ordinary,R){return missingHoles(R.length,ordinary,R);}
function ordinaryOf(R,H){const s=new Set(H);return triples(R.length).filter(t=>!s.has(t)&&!R.some((m,i)=>(t>>i&1)&&(m&(t^(1<<i)))===(t^(1<<i))));}
function parseDirections(E,h,parents,rows){
 if(rows)return rows.trim().split("\n").map(line=>{const a=line.trim().split(/\s+/).map(Number);return {i:a[0],R:a.slice(1)};});
 const directions=[];for(const [i,p]of parents.entries())boundedRows(11,p,h,R=>directions.push({i,R}));return directions;
}
function lift130(parents,directions,oldH,start=0,stop=directions.length){
 const n=11,node=2048,T=tables(n),{full,pairs,low,high,byLow,byHigh,allLow,allHigh,count}=T;
 const newH=6-oldH,out=[],stats={old:oldH,start,stop,orientations:0,eligible:0,admitted:0};
 for(const {i,R}of directions.slice(start,stop)){
 const O=parents[i],H=allHoles(O,R);if(H.length!==oldH)throw Error("source mismatch");
 stats.orientations++;const data=O.map(t=>[low[t],high[t]]),IL=new Int32Array(node),IH=new Int32Array(node),F=new Uint8Array(node);
 for(let mask=1;mask<node;mask++){const b=mask&-mask,v=31-Math.clz32(b),rest=mask^b;F[mask]=F[rest]+count[R[v]];IL[mask]=IL[rest]|(low[R[v]|b]&byLow[v]);IH[mask]=IH[rest]|(high[R[v]|b]&byHigh[v]);}
 const required=pairs.length-130+O.length-newH;
 for(let dest=0;dest<node;dest++){const f=count[dest]*(count[dest]-1)/2;if(f>required)continue;const left=full^dest;
 for(let inc=left;;inc=(inc-1)&left){if(f+F[inc]===required){stats.eligible++;
 const L=allLow&~(low[dest]|IL[inc]),U=allHigh&~(high[dest]|IH[inc]);let H0=L,H1=U;let first=null,ok=true;const bad=[];
 for(const pair of data){const [a,b]=pair;if((a&L)!==a||(b&U)!==b)continue;
 if(newH===0){ok=false;break;}if(newH===1){H0&=a;H1&=b;if(!(H0||H1)){ok=false;break;}}
 else {if(first===null)first=pair;bad.push(pair);}
 }
 if(ok){const sets=[];
 if(newH===0)sets.push([]);
 if(newH===1){for(let k=0;k<pairs.length;k++)if(k<26?(H0>>k&1):(H1>>(k-26)&1))sets.push([k]);}
 if(newH===2){const hit=first||[L,U],seen=new Set();for(let p=0;p<pairs.length;p++){if(!(p<26?(hit[0]>>p&1):(hit[1]>>(p-26)&1)))continue;
 let a=L,b=U;for(const [l,h]of bad){if(p<26?(l>>p&1):(h>>(p-26)&1))continue;a&=l;b&=h;if(!(a||b))break;}
 for(let q=0;q<pairs.length;q++)if(p!==q&&(q<26?(a>>q&1):(b>>(q-26)&1)))seen.add(64*Math.min(p,q)+Math.max(p,q));}
 for(const mark of seen)sets.push([mark>>6,mark&63]);}
 for(const labels of sets){const R1=R.map((m,x)=>m|((inc>>x&1)?node:0)).concat(dest),H1=H.concat(labels.map(k=>node|pairs[k]));
 const ordinary=ordinaryOf(R1,H1);if(ordinary.length!==130||H1.length!==6)throw Error("child mismatch");
 stats.admitted++;out.push({R:R1,H:H1});}
 }}if(!inc)break;}}
 }return {stats,out};
}
module.exports={words,parseDirections,lift130};
