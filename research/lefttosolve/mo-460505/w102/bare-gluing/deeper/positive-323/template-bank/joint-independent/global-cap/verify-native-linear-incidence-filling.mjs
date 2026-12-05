// Independently check every selected physical signed table and all 1,093
// point residues using explicit coordinates and the frozen nonvector lists.
export function checkSignedIncidenceFilling(g,fragments,fixed,possible,catalogue,filling,nativeRows,allowedSecondary) {
 const N=2187,{add,sub,rep,opp}=g,counts=new Uint16Array(N),supports=new Uint16Array(36),spaces=new Set,baseAxes=new Set,known=new Map(fixed.cells),native=new Map;
 function check(b,m){if(!b)throw Error(m);}
 for(const rows of nativeRows)for(const m of rows)native.set(m.support+':'+m.id,JSON.stringify(m.cells));
 const px=(i,j)=>3*catalogue.rows[i].reduce((v,z)=>3*v+z,0)+(catalogue.phases[i]+j)%3;
 for(const[a,b,c]of catalogue.specification){const X=[px(a,0),px(b,0),px(c,1)];for(let j=1;j<3;j++)for(let i=0;i<j;i++)baseAxes.add(rep[sub(X[i],X[j])]);baseAxes.add(rep[add(X[0],add(X[1],X[2]))]);}
 let nonnative=0,nativeCount=0,physicalNonvectorFibres=0,tripleRelations=0;const coefficients={1:0,2:0};
 for(const {coefficient:w,host:H}of filling) {
  check(w===1||w===2,'non-ternary coefficient');coefficients[w]++;
  const pairs=new Map(H.cells),axes=H.space,short=axes.filter(d=>pairs.get(d)===0);
  check(axes.length===13&&pairs.size===13&&short.length===4&&[...pairs.keys()].every(d=>axes.includes(d)&&rep[d]===d),'bad projective table');
  const k=[...axes].sort((a,b)=>a-b).join(',');check(!spaces.has(k),'repeated host space');spaces.add(k);
  for(const[d,t]of pairs){const pos=N*d+t;check(possible[pos>>3]&(1<<(pos&7)),'forbidden signed value');
   if(t){const arm=[d,rep[add(d,t)],rep[sub(d,t)]];check(new Set(arm).size===3&&arm.every(a=>pairs.get(a)===t)&&pairs.has(rep[t])&&pairs.get(rep[t])!==0,'invalid signed long orbit');}
   counts[d]+=w;
  }
  for(let i=0;i<short.length;i++)for(let j=0;j<i;j++)check(!short.includes(rep[add(short[i],short[j])])&&!short.includes(rep[sub(short[i],short[j])]),'three collinear local shorts');
  const vector=[0,...axes,...axes.map(d=>opp[d])],V=new Set(vector);check(V.size===27&&vector.every(a=>vector.every(b=>V.has(add(a,b)))),'the 27 vectors are not a subspace');
  if(H.support!==undefined){nativeCount++;supports[H.support]+=w;check(native.get(H.support+':'+H.id)===JSON.stringify(H.cells),'wrong native sign or source ID');if(H.support===19)check(allowedSecondary.has(H.id),'retired secondary');continue;}
  nonnative++;check(H.basis.length===3&&H.basis.every(a=>V.has(a)),'wrong supplied basis');
  const generated=new Set([0]);for(const a of H.basis){const old=[...generated];for(const b of old){generated.add(add(a,b));generated.add(sub(b,a));}}
  check(generated.size===27,'dependent space basis');check(axes.every(a=>!baseAxes.has(a)),'unexpected intersection with compulsory native base');
  const share=axes.filter(a=>known.has(a));check(share.length<=1&&share.every(a=>known.get(a)===0&&pairs.get(a)===0),'fixed host intersection');
  const cs=new Int16Array(N).fill(-1);let n=0;for(let x=0;x<N;x++)if(cs[x]<0){for(const v of vector)cs[add(x,v)]=n;n++;}check(n===81,'incorrect cosets');
  const key=new Int16Array(81).fill(-1),old=new Int16Array(81),second=new Int16Array(81);for(let f=0;f<fragments.length;f++){
   for(const x of fragments[f]){const j=cs[x];if(key[j]!==f){key[j]=f;old[j]=x;second[j]=-1;continue;}
    if(second[j]===-1){second[j]=x;continue;}
    const a=old[j],b=second[j];check(pairs.get(rep[sub(a,b)])===add(a,add(b,x)),'positive nonvector points violate the fixed signed coset');tripleRelations++;
   }physicalNonvectorFibres++;
  }
 }
 const pg=Array.from({length:N},(_,i)=>i).filter(i=>i&&rep[i]===i);check(pg.length===1093&&pg.every(i=>counts[i]%3===1),'point residue');
 check([...supports].every(v=>v%3===1),'a compulsory native support has incorrect residue');
 return {distinct_signed_host_spaces:spaces.size,native_spaces:nativeCount,nonnative_spaces:nonnative,coefficients,all_1093_point_residues:1,all_36_native_residues:1,nonvector_fragment_against_space_checks:physicalNonvectorFibres,signed_intersection_triples:tripleRelations,actual_weight_sum:coefficients[1]+2*coefficients[2],maximum_integer_point_multiplicity:Math.max(...counts)};
}
