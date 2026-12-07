export function exactSurvivors(pattern,model,charted,arithmetic){
 const {from,add,sub,mul,div,zero,one,two,values}=arithmetic(pattern,model,10);
 const k=model.lengths.length, old=model.lengths.map(from),d=Array.from({length:10},()=>Array(10).fill(zero));let slot=0;
 for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)d[i][j]=d[j][i]=old[pattern[slot++]];
 const tri=[];for(let i=0;i<10;i++)for(let j=i+1;j<10;j++)for(let z=j+1;z<10;z++){const a=d[i][j],b=d[i][z],c=d[j][z],U=sub(add(a,b),c);
   tri.push({i,j,z,a,b,c,U,H:sub(mul(mul(two,two),mul(a,b)),mul(U,U))})}
 const zeros=tri.map((t,i)=>t.H===zero?i:-1).filter(x=>x!==-1);
 for(const row of charted.branches)if(JSON.stringify(zeros)!==JSON.stringify(row.zeroGrams))throw Error("a positive-area actual triangle disappeared");
 function read(code){
  const block=1+k**3,m=Math.floor(code/block),j=code%block-1;
  return {geom:tri[m],u:j<0?zero:sub(old[Math.floor(j/k**2)],old[Math.floor(j/k)%k]),v:j<0?zero:sub(old[Math.floor(j/k**2)],old[j%k])};
 }
 function measure(code){const {geom:t,u,v}=read(code),{i,j,z,a,b,c,U,H}=t;
  const x=div(sub(mul(mul(two,b),add(a,u)),mul(U,add(b,v))),H),y=div(sub(mul(mul(two,a),add(b,v)),mul(U,add(a,u))),H);
  const w=sub(sub(one,x),y),spread=add(add(mul(mul(w,x),a),mul(mul(w,y),b)),mul(mul(x,y),c));
  const use=r=>sub(add(add(mul(w,r[i]),mul(x,r[j])),mul(y,r[z])),spread);
  return {code,row:Array.from({length:10},(_,q)=>use(d[q])),use};
 }
 const b=charted.branches[0], extras=b.descriptors.map(r=>measure(r[6])),rows=[...d,...extras.map(x=>x.row)];
 const material=v=>{const [a,b]=values[v];return [a.map(String),String(b)]}
 let gapTests=0;for(const [code,index]of b.decisions){const {geom:{i,j,z},u,v}=read(code),r=rows[index];
  if(sub(r[i],r[j])!==u||sub(r[i],r[z])!==v)throw Error("residue collision did not lift at descriptor "+code);
  gapTests+=2;
 }
 const complete=rows.map(r=>[...r]);for(let i=0;i<10;i++)complete[i].push(...extras.map(v=>v.row[i]));
 for(let i=0;i<extras.length;i++)for(let j=0;j<extras.length;j++)complete[i+10][j+10]=extras[j].use(extras[i].row);
 let n=complete.length;for(let i=0;i<n;i++)for(let j=0;j<n;j++){
  if(complete[i][j]!==complete[j][i]||(i===j)!==(complete[i][j]===zero))throw Error("nonsymmetric or fused exact model")
 }
 const counts={};for(let mask=0;mask<2**extras.length;mask++){
  const sites=Array.from({length:10},(_,i)=>i);for(let j=0;j<extras.length;j++)if((mask>>j)&1)sites.push(j+10);
  let m=new Map;for(let i=0;i<sites.length;i++)for(let j=i+1;j<sites.length;j++){const l=complete[sites[i]][sites[j]];m.set(l,(m.get(l)||0)+1)}
  if(m.size>7)continue;const profile=[...m.values()].sort((a,b)=>a-b);const code=sites.length+"/"+profile.filter(c=>c<=sites.length).length;
  counts[code]=(counts[code]||0)+1;
 }
 const labels=[...new Set(complete.flat())],hues=new Map(labels.map((e,i)=>[e,i]));
 return {zero_area_triangles:zeros,first_split_root:b.root,classified_surviving_descriptors:b.decisions.length,exact_spoke_difference_checks:gapTests,
         candidate_descriptors:extras.map(v=>v.code),actual_distance_values:labels.map(material),distance_matrix:complete.map(r=>r.map(v=>hues.get(v))),
         thirteen_and_adjacent_profiles:counts,lifted_survivors:b.decisions};
}
