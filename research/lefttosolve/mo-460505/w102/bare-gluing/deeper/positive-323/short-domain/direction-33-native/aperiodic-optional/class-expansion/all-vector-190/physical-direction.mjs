export function prepareDirectionInputs(g,flags,base,catalogue,primary,secondaryTables,nativeCells) {
  const {N,add,sub,rep,opp}=g;
  const known=new Int16Array(N).fill(-1);
  const set=(d,t)=>{if(known[d]>=0&&known[d]!==t)throw Error('Contradictory fixed assignments');known[d]=t;};
  const projective=(d,t)=>[d,rep[add(d,t)],rep[sub(d,t)],rep[t]];
  for(let d=1;d<N;d++)if(rep[d]===d&&g.D[d]>=0)set(d,g.D[d]);
  for(const [d,t]of primary)set(d,t);
  for(const [d,t]of secondaryTables[0])if(secondaryTables.every(row=>row.some(([x,y])=>x===d&&y===t)))set(d,t);
  const forcedNative=new Uint8Array(N),nonshort=new Uint8Array(N);
  for(const tri of catalogue.specification){
    const x=tri.map((r,i)=>3*catalogue.rows[r].reduce((a,b)=>3*a+b,0)+(catalogue.phases[r]+Number(i===2))%3);
    const d=rep[sub(x[1],x[0])],t=add(x[0],add(x[1],x[2]));
    for(const a of projective(d,t))forcedNative[a]=1;
  }
  if(forcedNative.reduce((a,b)=>a+b,0)!==144)throw Error('Original marked projective supports');
  for(const [d,t] of primary)if(t)for(const a of projective(d,t))forcedNative[a]=1;
  let changed;
  do {
    changed=false;
    for(let d=1;d<N;d++)if(known[d]>0){
      const axes=projective(d,known[d]);for(const a of axes)nonshort[a]=1;
      if(axes.some(a=>forcedNative[a]))for(const a of axes)if(!forcedNative[a]){forcedNative[a]=1;changed=true;}
    }
  } while(changed);
  const shorts=Array.from({length:N},(_,d)=>d).filter(d=>known[d]===0);
  for(let i=1;i<shorts.length;i++)for(let j=0;j<i;j++){
    nonshort[rep[add(shorts[i],shorts[j])]]=1;nonshort[rep[sub(shorts[i],shorts[j])]]=1;
  }
  const lin=(u,v)=>{const a=rep[u],b=rep[v],c=rep[add(u,v)],d=rep[sub(u,v)];let lo=1e9,next=1e9;for(const x of[a,b,c,d]){if(x<lo){next=lo;lo=x;}else if(x<next)next=x;}return N*lo+next;};
  const one=new Int16Array(N).fill(-1),two=new Map(),points=[];
  const merge=(x,t)=>x===undefined||x===-1||x===t?t:-2;
  for(let f=0;f<3481;f++){
    const F=[];for(let x=0;x<N;x++)if(flags[f*N+x]===1)F.push(x);points.push(F.length);
    if(F.length<3||F.length>27)throw Error('Nonvector fragment capacity');
    for(let i=2;i<F.length;i++)for(let j=1;j<i;j++)for(let k=0;k<j;k++){
      const x=F[i],y=F[j],z=F[k],a=rep[sub(x,y)],b=rep[sub(x,z)],c=rep[sub(y,z)],t=add(x,add(y,z));
      if(a===b){if(t!==0)throw Error('Affine triple signed sum');one[a]=merge(one[a],t);continue;}
      const key=lin(a,b);let data=two.get(key);if(!data)two.set(key,data=new Map());
      for(const d of[a,b,c])data.set(d,merge(data.get(d),t));
    }
  }
  const smallAxes=Array.from({length:26},(_,i)=>i+1).filter(x=>x===rep[x]),smallLines=[];
  for(const a of smallAxes)for(const b of smallAxes)if(a<b&&lin(a,b)===N*a+b)smallLines.push([a,b]);
  if(smallLines.length!==13)throw Error('Local plane incidence');
  return {g,base,nativeCells,known,nonshort,forcedNative,one,two,lin,smallLines,smallAxes,points,shorts};
}

export function screenOneDirection(E,d,templates) {
  const {g,base,nativeCells,known,nonshort,forcedNative,one,two,lin,smallLines,smallAxes}=E,{N,add,sub,rep,opp}=g;
  if(d<1||rep[d]!==d)throw Error('A canonical projective direction is required');
  const has=(buf,a,t)=>{const n=a*N+t;return !!(buf[n>>>3]&(1<<(n&7)));};
  const short=!(known[d]>0||nonshort[d]||has(base,d,0));
  const rows=templates.bank.filter(x=>x[0]===3);
  if(rows.length!==108||smallAxes.join()!==templates.axes.join())throw Error('Signed intrinsic template orbit');
  const excluded=[],surviving=[],grades={prior:0,native_upper:0,nonnative_upper:0,unsupported:0};
  for(let t=1;t<N;t++){
    if(rep[t]===d)continue;
    const arms=[d,rep[add(d,t)],rep[sub(d,t)]];
    if(arms.some(a=>has(base,a,t)||(known[a]>=0&&known[a]!==t))){grades.prior++;continue;}
    if(arms.every(a=>has(nativeCells,a,t))){grades.native_upper++;surviving.push([t,'native']);continue;}
    const U=[0,d,opp[d],t,add(d,t),sub(t,d),opp[t],sub(d,t),opp[add(d,t)]];
    const done=new Uint8Array(N),proof={visited:0,native:0,geometry:0,templates:0};for(const u of U)done[u]=1;
    let witness=null;
    for(let w=1;w<N;w++){
      if(done[w])continue;proof.visited++;
      const P=U.concat(U.map(v=>add(v,w)),U.map(v=>sub(v,w)));for(const v of P)done[v]=1;
      const axes=smallAxes.map(i=>rep[P[i]]);
      if(axes.some(a=>forcedNative[a])){proof.native++;continue;}
      const needs=axes.map(a=>one[a]),index=new Map(axes.map((a,i)=>[a,i]));
      const put=(a,v)=>{const i=index.get(a),q=needs[i];if(i===undefined)throw Error('Outside geometric support');needs[i]=q===-1||v===q?v:-2;};
      for(const a of axes)if(known[a]>=0)put(a,known[a]);
      for(const [a,b] of smallLines){const facts=two.get(lin(P[a],P[b]));if(facts)for(const [axis,val] of facts)put(axis,val);}
      if(needs.some(v=>v===-2||(v>=0&&!P.includes(v)))){proof.geometry++;continue;}
      const can=axes.map((a,i)=>P.map(v=>(needs[i]===-1||needs[i]===v)&&(v||!nonshort[a])&&!has(base,a,v)));
      let idx=-1;for(let n=0;n<rows.length;n++)if(rows[n].every((v,i)=>can[i][v])){idx=n;break;}
      if(idx>=0){witness=[t,'nonnative',w,idx];break;}
      proof.templates++;
    }
    if(witness){grades.nonnative_upper++;surviving.push(witness);}else{
      if(proof.visited!==121||proof.native+proof.geometry+proof.templates!==121)throw Error('Incomplete signed-line host quotient');
      grades.unsupported++;excluded.push([t,proof.native,proof.geometry,proof.templates]);
    }
  }
  if(Object.values(grades).reduce((a,b)=>a+b,0)!==N-3)throw Error('Nondegenerate sum partition');
  return {direction:d,short_still_possible:short,grades,excluded,surviving};
}
