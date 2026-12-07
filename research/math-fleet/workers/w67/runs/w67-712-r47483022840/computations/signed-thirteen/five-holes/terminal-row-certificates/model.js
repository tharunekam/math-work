function buildSignedThirteenRowModel(entry,settings={}) {
  const n=13,all=(1<<n)-1;
  const pop=mask=>{let total=0;for(;mask;mask&=mask-1)total++;return total;};
  const choose2=value=>value*(value-1)/2;
  const choose3=value=>value*(value-1)*(value-2)/6;
  const signatures=entry.signatures.slice();
  const special=entry.special_count;
  const holes=settings.holes||Array.from({length:entry.hole_count||5},(_,h)=>signatures.reduce((mask,word,v)=>mask|((word>>h&1)<<v),0));
  const degrees=settings.degrees||Array.from({length:n},(_,v)=>v<special?40-special:37);
  const score=settings.score??161;
  const maxRow=settings.maximum_row??7;
  const pairs=[],pairIndex=Array.from({length:n},()=>Array(n).fill(-1));
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){pairIndex[a][b]=pairIndex[b][a]=pairs.length;pairs.push([a,b]);}
  const holeDegree=signatures.map(pop),holePair=pairs.map(([a,b])=>pop(signatures[a]&signatures[b]));
  const contained=mask=>holes.reduce((total,hole)=>total+((hole&mask)===hole),0);
  function ordinaryCap(order,h) {
    let cap;
    if(order<3)cap=0;
    else if(order===3)cap=1;
    else if(order===4)cap=3;
    else if(order===5)cap=7;
    else if(order===6)cap=14;
    else if(order===7)cap=h===0?22:23;
    else if(order===8)cap=h===0?34:h===1?35:36;
    else if(order===9)cap=Math.min(54,48+2*h);
    else if(order===10)cap=[67,69,70,72,74,74,75][Math.min(h,6)];
    else if(order===11)cap=[92,93,95,96,98,100,100,101,101,102][Math.min(h,9)];
    else if(order===12){
      cap=Math.min(136,124+h,122+2*h);
      if(h===1)cap=Math.min(cap,123);
      if(h===2)cap=Math.min(cap,125);
      if(h===3)cap=Math.min(cap,126);
      if(h<=7)cap=Math.min(cap,131);
      if(h<=9)cap=Math.min(cap,132);
      if(h<=11)cap=Math.min(cap,134);
    }else throw Error("unsupported ordinary cap");
    return Math.min(cap,choose3(order)-h);
  }
  let lower=holePair.map(h=>-h),upper=holePair.map(h=>11-2*h);
  if(settings.pair_lower){lower=settings.pair_lower.slice();upper=settings.pair_upper.slice();}
  else {
    const intervalRows=[];
    for(let v=0;v<n;v++)intervalRows.push({indices:pairs.flatMap(([a,b],i)=>a===v||b===v?[i]:[]),low:2*degrees[v],high:2*degrees[v]});
    for(let mask=1;mask<=all;mask++){
      const size=pop(mask);
      if(size<2||size>6)continue;
      const indices=pairs.flatMap(([a,b],i)=>(mask>>a&1)&&(mask>>b&1)?[i]:[]);
      const inside=contained(mask),outside=contained(all^mask);
      let degreeSum=0;for(let v=0;v<n;v++)if(mask>>v&1)degreeSum+=degrees[v];
      intervalRows.push({indices,low:degreeSum-score-inside-outside,
        high:ordinaryCap(size,inside)-inside+ordinaryCap(n-size,outside)-outside-score+degreeSum});
    }
    let changed=true;
    while(changed){
      changed=false;
      for(const row of intervalRows){
        const sumLow=row.indices.reduce((total,i)=>total+lower[i],0),sumHigh=row.indices.reduce((total,i)=>total+upper[i],0);
        if(sumLow>row.high||sumHigh<row.low)throw Error("pair interval contradiction");
        for(const i of row.indices){
          const lo=Math.max(lower[i],row.low-sumHigh+upper[i]),hi=Math.min(upper[i],row.high-sumLow+lower[i]);
          if(lo>hi)throw Error("pair coordinate contradiction");
          changed||=lo!==lower[i]||hi!==upper[i];lower[i]=lo;upper[i]=hi;
        }
      }
    }
  }
  const restrictedProfiles=[];
  if(score===161&&holes.length===5){
    for(let removed=0;removed<n;removed++){
      if(degrees[removed]!==37||holeDegree[removed]!==2)continue;
      const universe=all^(1<<removed),localHoles=holes.filter(hole=>!(hole>>removed&1));
      const support=localHoles.reduce((mask,hole)=>mask|hole,0);
      if(localHoles.length!==3||pop(support)!==9)continue;
      if(Array.from({length:n},(_,v)=>v).some(v=>v!==removed&&(
        lower[pairIndex[v][removed]]!==degrees[v]-31||upper[pairIndex[v][removed]]!==degrees[v]-31)))continue;
      restrictedProfiles.push({removed,universe,support,isolates:universe^support});
    }
  }
  const normalizedZeroProfile=settings.normalize_restricted_zero_rows===false||restrictedProfiles.length!==1?null:restrictedProfiles[0];
  const targetFork=degrees.map((degree,v)=>66-degree-2*holeDegree[v]);
  const forkLower=upper.map((value,i)=>11-value-2*holePair[i]);
  const forkUpper=lower.map((value,i)=>11-value-2*holePair[i]);
  const baseColors=signatures.map((mask,v)=>degrees[v]+":"+mask);
  const sortedBase=baseColors.slice().sort().join("|");
  const transforms=[];
  if(settings.only_rows)transforms.push(baseColors);
  else {
    function permutations(prefix,remaining){
      if(!remaining.length){
        const colors=signatures.map((mask,v)=>{
          let image=0;for(let h=0;h<holes.length;h++)if(mask>>h&1)image|=1<<prefix[h];
          return degrees[v]+":"+image;
        });
        if(colors.slice().sort().join("|")===sortedBase)transforms.push(colors);
        return;
      }
      for(let i=0;i<remaining.length;i++)permutations(prefix.concat(remaining[i]),remaining.filter((_,j)=>j!==i));
    }
    permutations([],Array.from({length:holes.length},(_,i)=>i));
  }
  if(!transforms.length)throw Error("missing identity automorphism");
  function rowKey(v,destinations){
    let answer=null;
    for(const colors of transforms){
      const key=colors[v]+"|"+destinations.map(w=>colors[w]).sort().join(";");
      if(answer===null||key<answer)answer=key;
    }
    return answer;
  }
  function subsetKey(mask){
    let answer=null;
    for(const colors of transforms){
      const values=[];for(let v=0;v<n;v++)if(mask>>v&1)values.push(colors[v]);
      const key=values.sort().join(";");
      if(answer===null||key<answer)answer=key;
    }
    return answer;
  }
  const options=[],optionIndex=new Map(),actual=Array.from({length:n},()=>[]);
  const normal=Array.from({length:n},()=>new Map()),outgoing=Array.from({length:n},()=>new Map());
  const vertexForks=Array.from({length:n},()=>new Map()),pairForks=pairs.map(()=>new Map());
  const arcs=Array.from({length:n},()=>Array.from({length:n},()=>new Map()));
  function addValue(row,column,value){if(!value)return;const next=(row.get(column)||0)+value;if(next)row.set(column,next);else row.delete(column);}
  function add(row,source,weight=1){for(const [column,value]of source)addValue(row,column,weight*value);}
  for(let v=0;v<n;v++){
    const choices=settings.only_rows?[settings.only_rows[v]]:Array.from({length:1<<n},(_,mask)=>mask);
    for(const mask of choices){
      if(mask>>v&1)continue;
      const size=pop(mask);
      if(size>maxRow||choose2(size)>targetFork[v])continue;
      if(restrictedProfiles.some(profile=>{
        if(v===profile.removed)return false;
        const localMask=mask&profile.universe,localDegree=pop(localMask);
        return localDegree>5||(profile===normalizedZeroProfile&&localDegree===0);
      }))continue;
      if(holes.some(hole=>(hole>>v&1)&&pop(hole&mask)>=2))continue;
      const destinations=[];for(let w=0;w<n;w++)if(mask>>w&1)destinations.push(w);
      if(destinations.some(w=>size-1>forkUpper[pairIndex[v][w]]))continue;
      let valid=true;
      for(let a=0;a<destinations.length;a++)for(let b=a+1;b<destinations.length;b++)
        if(forkUpper[pairIndex[destinations[a]][destinations[b]]]<1)valid=false;
      if(!valid)continue;
      const key=rowKey(v,destinations);
      if(!optionIndex.has(key)){optionIndex.set(key,options.length);options.push({kind:"row",key});}
      const column=optionIndex.get(key);actual[v].push({mask,column});
      addValue(normal[v],column,1);addValue(outgoing[v],column,size);
      for(const w of destinations)addValue(arcs[v][w],column,1);
      for(let a=0;a<destinations.length;a++)for(let b=a+1;b<destinations.length;b++){
        const triple=[v,destinations[a],destinations[b]];
        for(const w of triple)addValue(vertexForks[w],column,1);
        for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)addValue(pairForks[pairIndex[triple[i]][triple[j]]],column,1);
      }
    }
  }
  class SparseTerms {
    constructor(row){
      this.data=new Int32Array(2*row.size);
      let offset=0;
      for(const [column,value]of row){this.data[offset++]=column;this.data[offset++]=value;}
      this.length=row.size;
    }
    *[Symbol.iterator](){
      for(let offset=0;offset<this.data.length;offset+=2)yield [this.data[offset],this.data[offset+1]];
    }
    slice(){return Array.from(this);}
    reduce(callback,initial){
      let value=initial,index=0;
      for(const term of this)value=callback(value,term,index++);
      return value;
    }
  }
  const constraints=[];
  function upperBound(row,bound,label){constraints.push({terms:new SparseTerms(row),bound,label});}
  function equal(row,bound,label){upperBound(row,bound,label+" upper");upperBound(new Map([...row].map(([column,value])=>[column,-value])),-bound,label+" lower");}
  for(let v=0;v<n;v++){equal(normal[v],1,"row "+v);equal(vertexForks[v],targetFork[v],"vertex forks "+v);}
  for(let i=0;i<pairs.length;i++){
    const [a,b]=pairs[i],row=new Map(arcs[a][b]);add(row,arcs[b][a]);
    upperBound(row,1,"no opposite "+a+" "+b);
    upperBound(pairForks[i],forkUpper[i],"pair upper "+a+" "+b);
    upperBound(new Map([...pairForks[i]].map(([column,value])=>[column,-value])),-forkLower[i],"pair lower "+a+" "+b);
  }
  const validLow=new Uint8Array(1<<n),maximumLow=new Uint8Array(1<<n);
  for(let mask=0;mask<=all;mask++){
    const size=pop(mask);
    if(size<=3)validLow[mask]=1;
    else if(size===4)validLow[mask]=contained(mask)>0?1:0;
    else{
      validLow[mask]=1;
      for(let word=mask;word;word&=word-1)if(!validLow[mask^(word&-word)]){validLow[mask]=0;break;}
    }
    if(validLow[mask])maximumLow[mask]=size;
    else for(let word=mask;word;word&=word-1)maximumLow[mask]=Math.max(maximumLow[mask],maximumLow[mask^(word&-word)]);
  }
  function sourceConstraint(mask){
    const size=pop(mask),needed=size-maximumLow[mask];
    if(needed<=0)return;
    const row=new Map();
    for(let v=0;v<n;v++)if(mask>>v&1)for(const option of actual[v])if(pop(option.mask&mask)>=2)addValue(row,option.column,-1);
    upperBound(row,-needed,"source count "+mask);
  }
  const representatives=new Map();
  for(let mask=1;mask<all;mask++)if(pop(mask)>=3)representatives.set(subsetKey(mask),mask);
  for(const mask of representatives.values()){
    const size=pop(mask),h=contained(mask),needed=choose3(size)-h-ordinaryCap(size,h);
    const row=new Map();
    for(let v=0;v<n;v++)if(mask>>v&1)for(const option of actual[v])addValue(row,option.column,choose2(pop(option.mask&mask)));
    if(size===3)upperBound(row,1-h,"triple capacity "+mask);
    if(needed>0)upperBound(new Map([...row].map(([column,value])=>[column,-value])),-needed,"induced cap "+mask);
    if(settings.source_counts!==false)sourceConstraint(mask);
    if(settings.forest_caps!==false&&h===0&&size>=4){
      const arcRow=new Map();
      for(let v=0;v<n;v++)if(mask>>v&1)for(let w=0;w<n;w++)if(w!==v&&(mask>>w&1))add(arcRow,arcs[v][w],-1);
      upperBound(arcRow,size-choose2(size),"hole-free arc cap "+mask);
    }
  }
  if(settings.source_counts!==false)sourceConstraint(all);
  const incoming=Array.from({length:n},()=>new Map());
  for(let j=0;j<n;j++){
    for(let i=0;i<n;i++)if(i!==j)add(incoming[j],arcs[i][j]);
    const row=new Map(incoming[j]);add(row,outgoing[j],2);
    upperBound(row,12+204-score-degrees[j],"one clone "+j);
  }
  for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j){
    const pair=pairIndex[i][j],row=new Map(pairForks[pair]);
    add(row,outgoing[j],2);add(row,incoming[j]);add(row,arcs[i][j],-1);add(row,arcs[j][i],-2);
    upperBound(row,22-2*holePair[pair]+degrees[i]-degrees[j]+161-score,"replacement "+i+" "+j);
    const tilted=new Map();add(tilted,pairForks[pair],5);add(tilted,outgoing[j],11);add(tilted,incoming[j],6);
    add(tilted,arcs[i][j],-6);add(tilted,arcs[j][i],-11);
    upperBound(tilted,121-11*holePair[pair]+5*(degrees[i]-degrees[j])-holeDegree[i]+holeDegree[j]+800-(5*score-holes.length),"tilted replacement "+i+" "+j);
  }
  let lowSetColumns=0;
  if(settings.source_polytope!==false){
    const total=new Map(),marginals=Array.from({length:n},()=>new Map()),setOrbits=new Map();
    for(let mask=0;mask<=all;mask++)if(score===161?(pop(mask)<=3&&contained(mask)===0):validLow[mask]){
      const key=subsetKey(mask);
      if(!setOrbits.has(key)){
        setOrbits.set(key,options.length);
        options.push({kind:"low-source-set",mask,key});
        lowSetColumns++;
      }
      const column=setOrbits.get(key);
      addValue(total,column,1);
      for(let v=0;v<n;v++)if(mask>>v&1)addValue(marginals[v],column,-1);
    }
    equal(total,1,"low-source distribution");
    for(let v=0;v<n;v++){
      for(const option of actual[v])if(pop(option.mask)<=1)addValue(marginals[v],option.column,1);
      equal(marginals[v],0,"low-source marginal "+v);
    }
  }
  const allDeletionStar=score===161&&Array.from({length:n},(_,v)=>v).every(v=>
    493-(4*(score-degrees[v])-(holes.length-holeDegree[v]))<5);
  if(score===161){
    const globalLow=new Map();
    for(let u=0;u<n;u++)for(const option of actual[u])if(pop(option.mask)<=1)addValue(globalLow,option.column,1);
    upperBound(globalLow,3,"maximum-F low-source count");
    for(const hole of holes)for(let u=0;u<n;u++)if(hole>>u&1){
      const row=new Map(),threshold=allDeletionStar?2:1;
      for(const option of actual[u])if(pop(option.mask)<=threshold)addValue(row,option.column,1);
      for(let v=0;v<n;v++)if(v!==u&&(hole>>v&1))add(row,arcs[v][u],-1);
      upperBound(row,0,"low-row hole predecessors "+hole+" "+u);
    }
  }
  for(let removed=0;removed<n;removed++){
    const universe=all^(1<<removed),localHoles=holes.filter(hole=>!(hole>>removed&1));
    const slack=493-(4*(score-degrees[removed])-localHoles.length);
    if(slack>=5)continue;
    const lowRows=Array.from({length:n},()=>new Map());
    for(let u=0;u<n;u++)if(u!==removed)for(const option of actual[u])
      if(pop(option.mask&universe)<=1)addValue(lowRows[u],option.column,1);
    const total=new Map();for(const row of lowRows)add(total,row);
    upperBound(total,3,"local low-source count "+removed);
    for(const hole of localHoles)for(let u=0;u<n;u++)if(hole>>u&1){
      const row=new Map(lowRows[u]);
      for(let v=0;v<n;v++)if(v!==u&&(hole>>v&1))add(row,arcs[v][u],-1);
      upperBound(row,0,"local low-row predecessors "+removed+" "+hole+" "+u);
    }
  }
  const fullTiltSlack=800-(5*score-holes.length);
  for(let u=0;u<n;u++)for(let v=0;v<n;v++)if(u!==v){
    const row=new Map();
    for(const option of actual[u])if(!(option.mask>>v&1)){
      const k=pop(option.mask),t=holes.reduce((total,hole)=>total+(
        (hole>>u&1)&&(hole>>v&1)&&Boolean(hole&option.mask)),0);
      if(11*t-5*k>fullTiltSlack)addValue(row,option.column,1);
    }
    if(row.size){add(row,arcs[v][u],-1);upperBound(row,0,"blank-arc tilted addition "+u+" "+v);}
  }
  const localVertices=settings.local_clone_vertices||(
    score===161&&holes.length===5?Array.from({length:n},(_,v)=>v).filter(v=>degrees[v]===37&&holeDegree[v]===2):[]);
  const tripleForkCache=new Map();
  function tripleForkRow(mask){
    if(!tripleForkCache.has(mask)){
      const row=new Map();
      for(let centre=0;centre<n;centre++)if(mask>>centre&1){
        const destinations=mask^(1<<centre);
        for(const option of actual[centre])if((option.mask&destinations)===destinations)addValue(row,option.column,1);
      }
      tripleForkCache.set(mask,row);
    }
    return tripleForkCache.get(mask);
  }
  for(const profile of restrictedProfiles){
    const isolated=[];
    for(let v=0;v<n;v++)if(profile.isolates>>v&1)isolated.push(v);
    for(let a=0;a<isolated.length;a++)for(let b=a+1;b<isolated.length;b++){
      const i=isolated[a],j=isolated[b],pair=pairIndex[i][j];
      const row=new Map();add(row,pairForks[pair],-1);
      add(row,tripleForkRow((1<<i)|(1<<j)|(1<<profile.removed)),1);
      upperBound(row,-4,"E127 isolated pair fork lower "+profile.removed+" "+i+" "+j);
    }
  }
  for(const removed of localVertices){
    const localScore=score-degrees[removed],localHoles=holes.length-holeDegree[removed];
    const slack=493-(4*localScore-localHoles);
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)if(i!==j&&i!==removed&&j!==removed){
      const pair=pairIndex[i][j],leftPair=pairIndex[i][removed],rightPair=pairIndex[j][removed];
      const tripleMask=(1<<i)|(1<<j)|(1<<removed);
      const localPairHole=holePair[pair]-(holes.includes(tripleMask)?1:0);
      const leftHole=holeDegree[i]-holePair[leftPair],rightHole=holeDegree[j]-holePair[rightPair];
      const degreeDifference=degrees[i]-degrees[j]+2*(holePair[leftPair]-holePair[rightPair]);
      const row=new Map();
      add(row,pairForks[pair],4);add(row,tripleForkRow(tripleMask),-4);
      add(row,outgoing[j],9);add(row,arcs[j][removed],-9);
      add(row,incoming[j],5);add(row,arcs[removed][j],-5);
      add(row,arcs[i][j],-5);add(row,arcs[j][i],-9);
      add(row,pairForks[leftPair],-4);add(row,pairForks[rightPair],4);
      upperBound(row,90-9*localPairHole+4*degreeDifference-leftHole+rightHole+slack,
        "local tilted replacement "+removed+" "+i+" "+j);
    }
  }
  for(const profile of restrictedProfiles){
    for(let mask=0;mask<=all;mask++){
      if((mask&profile.universe)!==mask||pop(mask)!==4||contained(mask)!==1)continue;
      const row=new Map();
      for(let u=0;u<n;u++)if(mask>>u&1)for(let v=0;v<n;v++)
        if(v!==u&&(mask>>v&1))add(row,arcs[u][v],-1);
      upperBound(row,-1,"E127 nonblank four-set "+profile.removed+" "+mask);
    }
  }
  let histogramColumns=0;
  for(const profile of restrictedProfiles){
    const localHoles=holes.filter(hole=>!(hole>>profile.removed&1));
    for(const hole of localHoles)for(let u=0;u<n;u++)if(hole>>u&1){
      const row=new Map();
      for(const option of actual[u])if(pop(option.mask&profile.universe)<=2)addValue(row,option.column,1);
      for(let v=0;v<n;v++)if(v!==u&&(hole>>v&1))add(row,arcs[v][u],-1);
      upperBound(row,0,"E127 low-two-row predecessors "+profile.removed+" "+hole+" "+u);
    }
    const histograms=[];
    function enumerateHistograms(degree,remaining,forks,counts){
      if(degree===5){
        if(forks+10*remaining===90){
          const histogram=counts.concat(remaining);
          if(histogram[5]===9)return;
          if(histogram[3]>histogram[2]+4*histogram[4])return;
          if(profile===normalizedZeroProfile&&histogram[0]!==0)return;
          histograms.push(histogram);
        }
        return;
      }
      for(let count=0;count<=remaining;count++)
        enumerateHistograms(degree+1,remaining-count,forks+choose2(degree)*count,counts.concat(count));
    }
    enumerateHistograms(0,12,0,[]);
    const normalization=new Map(),counts=Array.from({length:6},()=>new Map());
    for(const histogram of histograms){
      const column=options.length;
      options.push({kind:"E127 histogram",removed:profile.removed,counts:histogram});
      histogramColumns++;
      addValue(normalization,column,1);
      for(let degree=0;degree<=5;degree++)addValue(counts[degree],column,-histogram[degree]);
    }
    equal(normalization,1,"E127 histogram distribution "+profile.removed);
    for(let u=0;u<n;u++)if(u!==profile.removed)for(const option of actual[u])
      addValue(counts[pop(option.mask&profile.universe)],option.column,1);
    for(let degree=0;degree<=5;degree++)equal(counts[degree],0,"E127 histogram degree "+profile.removed+" "+degree);
  }
  return {index:entry.index,signatures,holes,degrees,score,maximum_row:maxRow,pair_lower:lower,pair_upper:upper,
    restricted_profiles:restrictedProfiles,normalized_zero_profile:normalizedZeroProfile?.removed??null,all_deletion_star:allDeletionStar,transformations:transforms.length,row_options:options.length-lowSetColumns-histogramColumns,low_set_columns:lowSetColumns,histogram_columns:histogramColumns,
    options,constraints,actual};
}
module.exports=buildSignedThirteenRowModel;
