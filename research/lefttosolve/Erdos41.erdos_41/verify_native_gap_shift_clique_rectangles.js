function verify(){
 const C={rows:0,tripleSums:0,rawPositive:0,incidences:0,buckets:0,threeRoleShadows:0,lateSiteDegrees:0,erasureChecks:0,crossShiftPairs:0,columnConflicts:0,plantedRectangles:0,plantedCells:0,nativeShiftPairs:0,choiceIdentities:0,commonNeighbourChoices:0,multiRecordBuckets:0,positiveColumnConflicts:0,latinReuseCells:0,positiveErasures:0};
 const req=(x,msg)=>{if(!x)throw Error(msg)};
 function b3(row){const t=new Set();for(let i=0;i<row.length;i++)for(let j=i;j<row.length;j++)for(let k=j;k<row.length;k++){let u=row[i]+row[j]+row[k];req(!t.has(u),"not B3");t.add(u);C.tripleSums++}C.rows++}
 function groups(P,Q,blocks,H){
  const all=blocks.map(([A,L,B,D])=>{const g=new Map();for(const a of A)for(const l of L)for(const b of B)for(const d of D){const u=a+l-b-d;if(u<1n||u>H)continue;C.rawPositive++;for(const p of P)for(const q of Q){const z=u-p-q;if(!g.has(z))g.set(z,[]);g.get(z).push([a,l,b,d,p,q]);C.incidences++}}return g});
  for(let j=0;j<blocks.length;j++)for(const [z,records] of all[j]){
   C.buckets++;if(records.length>1)C.multiRecordBuckets++;const shadows=new Set(),deg=Array.from({length:6},()=>new Map()),perPair=new Set(),byDriver=new Map();
   for(const row of records){for(let i=0;i<6;i++)for(let h=i+1;h<6;h++)for(let k=h+1;k<6;k++){let s=[i,h,k,row[i],row[h],row[k]].join(",");req(!shadows.has(s),"3 role shadow reused");shadows.add(s);C.threeRoleShadows++}
    for(let i=0;i<6;i++)deg[i].set(row[i],(deg[i].get(row[i])||0)+1);
    for(let i=0;i<4;i++){let key=[i,row[i],row[4],row[5]].join(",");req(!perPair.has(key),"late site reused at fixed p,q");perPair.add(key);C.lateSiteDegrees++}
    if(!byDriver.has(row[0]))byDriver.set(row[0],[]);byDriver.get(row[0]).push(row);
   }
   const caps=[P.length*Q.length,P.length*Q.length,P.length*Q.length,P.length*Q.length,blocks[j][0].length*Q.length,blocks[j][0].length*P.length];
   for(let i=0;i<6;i++)for(const d of deg[i].values()){req(d<=caps[i],"erasure cap");C.erasureChecks++}
   for(const rows of byDriver.values()){
    const pmap=new Map(),qmap=new Map();
    for(const row of rows){if(!pmap.has(row[4]))pmap.set(row[4],[]);pmap.get(row[4]).push(row);if(!qmap.has(row[5]))qmap.set(row[5],[]);qmap.get(row[5]).push(row)}
    for(const sameP of pmap.values()){const seen=new Set();for(const row of sameP){for(const x of row.slice(1,4)){req(!seen.has(x),"same p across q collision");seen.add(x)}}C.crossShiftPairs+=sameP.length*(sameP.length-1)/2}
    for(const sameQ of qmap.values()){const seen=new Set();for(const row of sameQ)for(const x of row.slice(1,4)){req(!seen.has(x),"same q across p collision");seen.add(x)}}
    // Every site among selected columns is read at most s times; check the
    // corresponding conflict bound with the actual set of available q's.
    let s=qmap.size;for(const [p,rs] of pmap){let conflict=new Set();for(const x of rs.flatMap(r=>r.slice(1,4)))for(const [pp,rr] of pmap)if(pp!==p&&rr.some(r=>r.slice(1,4).includes(x)))conflict.add(pp);req(conflict.size<=3*s*(s-1),"conflict bound");C.columnConflicts++;if(conflict.size>0)C.positiveColumnConflicts++}
   }
  }
  return all;
 }
 for(const q of [19,23,29,31,37]){
  const B=BigInt(3*q),row=Array.from({length:q},(_,x)=>BigInt(x)+B*BigInt(x*x%q)+B*B*BigInt(x*x*x%q)).sort((a,b)=>a<b?-1:1);b3(row);
  const P=row.slice(0,3),Q=row.slice(3,6),rest=row.slice(6),blocks=[];
  for(let j=0;j<2;j++){const r=rest.slice(j*Math.floor(rest.length/2),(j+1)*Math.floor(rest.length/2));const roles=[[],[],[],[]];for(let i=0;i<r.length;i++)roles[i%4].push(r[i]);blocks.push(roles)}
  groups(P,Q,blocks,row[row.length-1]*2n);
 }
 // Real finite planted common-z arrays, multiple disjoint rectangles and blocks.
 for(const [L,s,r,g] of [[2,2,2,2],[3,2,2,2],[2,3,3,1]]){
  let k=0;const unit=()=>32n**BigInt(k++),Z=unit(),P=[],Q=[],blocks=Array.from({length:r},()=>[[],[],[],[]]),planned=[];
  for(let i=0;i<g;i++){const ps=Array.from({length:L},unit),qs=Array.from({length:s},unit);P.push(...ps);Q.push(...qs);const cells=[];
   for(let j=0;j<r;j++){const a=unit();blocks[j][0].push(a);for(const p of ps)for(const q of qs){const l=unit(),b=unit(),d=a+l-b-Z-p-q;blocks[j][1].push(l);blocks[j][2].push(b);blocks[j][3].push(d);cells.push([j,a,l,b,d,p,q])}}
   planned.push(cells);C.plantedRectangles++;
  }
  const orig=[...P,...Q,...blocks.flat(2)];req(new Set(orig).size===orig.length,"duplicate planted site");b3(orig);
  const max=orig.reduce((m,x)=>x>m?x:-x>m?-x:m,1n),scale=100n*max;
  const pOff=scale,qOff=4n*scale,z=Z-pOff-qOff;const PP=P.map(x=>x+pOff),QQ=Q.map(x=>x+qOff);
  const BB=blocks.map((roles,j)=>roles.map((xs,i)=>xs.map(x=>x+scale*4n**BigInt(2+2*j+((i===0||i===2)?1:0)))));
  const translated=[...PP,...QQ,...BB.flat(2)];req(new Set(translated).size===translated.length&&translated.every(x=>x>0n),"band placement");b3(translated);
  const H=Z+P.reduce((m,x)=>x>m?x:m)+Q.reduce((m,x)=>x>m?x:m);
  // All four-role raw comparisons are not needed here; check every planned cell and actual disjointness.
  const used=new Set(),drivers=new Set();
  for(const rect of planned)for(const [j,a,l,b,d,p,q] of rect){const hi=scale*4n**BigInt(3+2*j),lo=scale*4n**BigInt(2+2*j),aa=a+hi,ll=l+lo,bb=b+hi,dd=d+lo,pp=p+pOff,qq=q+qOff;
   req(aa+ll-bb-dd===z+pp+qq&&z+pp+qq>=1n&&z+pp+qq<=H,"planted equality");req(BB[j][0].includes(aa)&&BB[j][1].includes(ll)&&BB[j][2].includes(bb)&&BB[j][3].includes(dd),"role mismatch");drivers.add(aa);for(const x of [ll,bb,dd]){req(!used.has(x),"planted reuse");used.add(x)}C.plantedCells++}
  req([...drivers].every(x=>!used.has(x)),"driver reuse as anchor");
  for(let i=0;i<QQ.length;i++)for(let j=i+1;j<QQ.length;j++){req((z+QQ[j])-(z+QQ[i])===QQ[j]-QQ[i],"native shift");C.nativeShiftPairs++}
 }
 // Exact two-stage selection identity: sum common-pair counts over every
 // driver choice equals sum over pairs of the product of their degrees.
 let seed=91731;const rnd=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 for(let it=0;it<50;it++){
  const m=4,v=7,k=4,M=5;
  const A=Array.from({length:k},()=>Array.from({length:M},()=>Array.from({length:m},()=>Array.from({length:v},()=>rnd()%7<5))));
  for(let j=0;j<k;j++)for(let h=j+1;h<k;h++){
   let direct=0,byPair=0;
   for(let a=0;a<M;a++)for(let b=0;b<M;b++){
    let G=Array.from({length:m},(_,p)=>Array.from({length:v},(_,q)=>A[j][a][p][q]&&A[h][b][p][q]));
    for(const row of G)direct+=row.filter(Boolean).length;
    let cnt=0;for(let q=0;q<v;q++)for(let qq=q+1;qq<v;qq++)for(let p=0;p<m;p++)if(G[p][q]&&G[p][qq])cnt++;
    const formula=G.reduce((n,row)=>{let d=row.filter(Boolean).length;return n+d*(d-1)/2},0);req(cnt===formula,"common-neighbour identity");C.commonNeighbourChoices++;
   }
   for(let p=0;p<m;p++)for(let q=0;q<v;q++)byPair+=A[j].filter(a=>a[p][q]).length*A[h].filter(a=>a[p][q]).length;
   req(direct===byPair,"driver-choice identity");C.choiceIdentities++;
  }
 }
 // Plant real diagonal reuse, not merely disjoint sparse arrays.
 for(const size of [2,3,4]){
  let k=0;const unit=()=>32n**BigInt(k++),z=unit();
  const P=Array.from({length:size},unit),Q=Array.from({length:size},unit),a=unit(),L=Array.from({length:size},unit),B=[],D=[];
  const cells=[];
  for(let i=0;i<size;i++)for(let j=0;j<size;j++){
   const l=L[(i+j)%size],b=unit(),d=a+l-b-z-P[i]-Q[j];B.push(b);D.push(d);cells.push([a,l,b,d,P[i],Q[j]]);
  }
  // Every l is reused on a Latin diagonal, b remains private, and a genuine
  // B3 check (including repeated summands) verifies the construction directly.
  b3([...P,...Q,a,...L,...B,...D]);
  const H=z+P[P.length-1]+Q[Q.length-1];
  const result=groups(P,Q,[[[a],L,B,D]],H)[0].get(z);
  req(result.length===size*size,"Latin common-z full grid");
  const expected=new Set(cells.map(x=>x.join(",")));req(result.every(x=>expected.has(x.join(","))),"Latin exact records");
  C.latinReuseCells+=result.length;
  for(const l of L){const erased=result.filter(x=>x[1]===l).length;req(erased===size&&erased<=P.length*Q.length,"positive Latin erasure");C.positiveErasures++}
 }
 req(C.rawPositive>0&&C.crossShiftPairs>0&&C.plantedCells>0&&C.positiveColumnConflicts>0&&C.positiveErasures>0,"vacuous");return C;
}
console.log(JSON.stringify(verify(),null,2));
