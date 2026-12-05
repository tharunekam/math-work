import {prepareAugmented} from '../augmented-intersections/verify-augmented-leaves.mjs';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {pathToFileURL} from 'node:url';

export function testP1Self(env,root,fixedNewPoint=null,loops=80){
 const {G,primary,baseDefects,p1Outside,bare,positives,negative}=env,N=G.N,{rep,opp,add,sub}=G,first=2;
 const inside=new Set(positives[first]),dtable=baseDefects.slice(),nonshort=new Set(),short=new Set(),steps=[];
 for(const [a,t] of [...primary,...root])dtable[a]=dtable[opp[a]]=t;
 for(let a=1;a<N;a++)if(rep[a]===a&&dtable[a]>=0){const t=dtable[a];if(t){[a,rep[add(a,t)],rep[sub(a,t)],rep[t]].forEach(v=>nonshort.add(v));}else short.add(a);}
 const host=[new Map(primary),new Map(root)],outside=x=>bare[N*first+x]===2||p1Outside.has(x);
 if(fixedNewPoint!==null){if(inside.has(fixedNewPoint)||outside(fixedNewPoint))throw Error('Preclassified optional point');inside.add(fixedNewPoint);}
 const fail=(why,...data)=>({result:'excluded',steps,why,data,member:fixedNewPoint});
 for(let pass=0;pass<loops;pass++){let changed=false;
  const A=[...inside];for(let i=1;i<A.length;i++)for(let j=0;j<i;j++){const x=A[j],y=A[i],d=rep[sub(x,y)],t=dtable[d];if(t<0)continue;const z=sub(t,add(x,y));if(inside.has(z))continue;steps.push(['join',x,y,t,z]);if(outside(z))return fail('exterior',z);inside.add(z);A.push(z);changed=true;if(A.length>=28)return fail('28',A.slice(0,28));}
  const shifts=new Map();for(const x of A)for(const y of A)if(x!==y){const v=sub(y,x);if(rep[v]!==v)continue;let bucket=shifts.get(v);if(!bucket)shifts.set(v,bucket=[]);bucket.push(x);}
  for(const [w,C] of shifts){if(C.length>=4)return fail('four_common',w,C.slice(0,4));if(C.length!==3)continue;
   const [x,y,z]=C,t=add(x,add(y,z)),axes=[...new Set([rep[sub(x,y)],rep[sub(y,z)],rep[sub(z,x)]])].sort((a,b)=>a-b);
   const bad=axes.find(a=>dtable[a]>=0&&dtable[a]!==t);if(bad!==undefined)return fail('fixed_incompatible',w,C,bad,t,dtable[bad]);
   const no=axes.find(a=>negative[(N*a+t)>>3]>>((N*a+t)&7)&1);if(no!==undefined)return fail('negative',w,C,no,t);
   if(!t&&nonshort.has(axes[0]))return fail('nonshort',w,C,axes[0]);
   if(t){const L=[...axes,rep[t]];const q=L.find(a=>short.has(a));if(q!==undefined)return fail('short_on_long',w,C,q);for(const [i,M] of host.entries()){const a=L.find(d=>M.has(d));if(a!==undefined&&M.get(axes[0])!==t)return fail('fixed_host',w,C,i,a);}}
   if(axes.some(a=>dtable[a]<0)){steps.push(['aperiodic_line',w,C,axes,t]);for(const a of axes)dtable[a]=dtable[opp[a]]=t;if(t){for(const v of [...axes,rep[t]])nonshort.add(v);}else{const a=axes[0];for(const b of short)for(const c of [rep[add(a,b)],rep[sub(a,b)]])if(short.has(c))return fail('short_cap',a,b,c);short.add(a);}changed=true;}
  }
  if(!changed)return {result:'bounded',steps,positive:A.length,member:fixedNewPoint};
 }
 throw Error('Unresolved self-closure limit');
}

export function p1Index(E){const {G,primary,baseDefects,positives}=E,{N,add,sub,opp,rep}=G,T=baseDefects.slice();for(const [d,v]of primary)T[d]=T[opp[d]]=v;
 function canonical(x,y,z){const C=[x,y,z];let key=Infinity,origins=[];for(const a of C){const ds=C.filter(b=>b!==a).map(b=>sub(b,a)).sort((u,v)=>u-v);const n=N*ds[0]+ds[1];if(n<key){origins=[];key=n;}if(n===key)origins.push(a);}return [key,origins];}
 const dict=new Map(),sets=positives.map(a=>new Set(a));for(let f=0;f<positives.length;f++){const Q=positives[f];for(let i=2;i<Q.length;i++)for(let j=1;j<i;j++)for(let l=0;l<j;l++){const x=Q[l],y=Q[j],z=Q[i],t=add(x,add(y,z));if(T[rep[sub(y,x)]]===t)continue;const [key,origins]=canonical(x,y,z);let A=dict.get(key);if(!A)dict.set(key,A=[]);for(const o of origins)A.push(f*N+o);}}
 return {canonical,dict,sets};}

export function glueOptional(E,index,hyp,moreOutside,options={}){
 const {G,bare,positives,primary,baseDefects,negative}=E,{N,add,sub,opp,rep}=G,{dict,canonical,sets}=index;
 const S=new Set(positives[2]),alpha=new Map([[2,0]]),T=baseDefects.slice(),M=new Map(primary),ops=[],aliasList=[[2,0]];
 for(const[d,t]of primary)T[d]=T[opp[d]]=t;
 if(hyp!==null)S.add(hyp);
 const flag=(f,v)=>bare[f*N+v],alOut=x=>{if(moreOutside.has(x))return ['P1_prior',x];for(const [f,w]of aliasList)if(flag(f,sub(x,w))===2)return [f,w,sub(x,w)];return null;};
 const finish=(cause,...data)=>({state:'excluded',hyp,ops,cause,data});
 const lineData=C=>{const [a,b,c]=C,t=add(a,add(b,c));return[t,[...new Set([rep[sub(a,b)],rep[sub(b,c)],rep[sub(c,a)]])].sort((p,q)=>p-q)];};
 function falseLine(C){const[t,ds]=lineData(C);for(const d of ds){if(T[d]>=0&&T[d]!==t)return ['fixed',d,T[d]];const k=N*d+t;if(negative[k>>3]>>(k&7)&1)return ['negative',d,t];}
  if(t!==0){const L=[...ds,rep[t]];const short=L.find(d=>T[d]===0);if(short!==undefined)return ['short_on_long',short];const m=L.find(d=>M.has(d));if(m!==undefined&&M.get(ds[0])!==t)return ['marked_host',m,ds[0],t];}
  return null;}
 function addMember(x){S.add(x);const out=alOut(x);if(out)return finish('member_exterior',x,out);if(S.size>27)return finish('capacity',[...S].slice(0,28));return null;}
 function forceLine(f,w,C,sep){const [t,ds]=lineData(C);ops.push(['L',f,w,C,sep]);const ne=falseLine(C);if(ne)return finish('line_contradiction',ne);for(const d of ds)T[d]=T[opp[d]]=t;return null;}
 let count=0;
 for(let round=0;round<(options.roundLimit||120);round++){
   let grew=false,A=[...S];
   for(let i=1;i<A.length;i++)for(let j=0;j<i;j++){const x=A[j],y=A[i],d=rep[sub(x,y)],t=T[d];if(t<0)continue;const z=sub(t,add(x,y));if(S.has(z))continue;ops.push(['J',x,y,z]);let bad=addMember(z);if(bad)return bad;A.push(z);grew=true;}
   const translate=new Map();for(const x of A)for(const y of A)if(x!==y){const w=sub(y,x);if(rep[w]!==w)continue;if(!translate.has(w))translate.set(w,[]);translate.get(w).push(x);}
   for(const [w,C] of translate){if(C.length<3)continue;if(C.length>3)return finish('self_four',w,C.slice(0,4));
    const [t,ds]=lineData(C);if(ds.every(d=>T[d]===t))continue;const z=forceLine(2,w,C,['self',w]);if(z)return z;grew=true;}
   const seen=new Set();let restart=false;
   for(let i=2;i<A.length&&!restart;i++)for(let j=1;j<i&&!restart;j++)for(let h=0;h<j&&!restart;h++){
     const tri=[A[h],A[j],A[i]],v=add(tri[0],add(tri[1],tri[2]));if(T[rep[sub(tri[0],tri[1])]]===v)continue;
     const [key,origins]=canonical(...tri),matches=dict.get(key);if(!matches)continue;
     for(const a of origins){for(const packed of matches){const f=Math.floor(packed/N),w=sub(a,packed%N),id=f*N+w;if(seen.has(id)||alpha.get(f)===w)continue;seen.add(id);
       const Q=positives[f],C=A.filter(x=>sets[f].has(sub(x,w)));if(C.length<3)continue;
       let sep;if(alpha.has(f))sep=['different_translate',f,alpha.get(f),w];
       else{const u=A.find(x=>flag(f,sub(x,w))===2);if(u!==undefined)sep=['P_exterior_Q',u];else{const b=Q.find(y=>alOut(add(y,w))!==null);if(b!==undefined)sep=['Q_exterior_P',b,alOut(add(b,w))];}}
       const why=C.length>=4?['four_points']:falseLine(C.slice(0,3));
       if(why){if(sep)return finish('separate_equal',f,w,C.slice(0,4),sep,why);
         ops.push(['E',f,w,C.slice(0,4),why]);alpha.set(f,w);aliasList.push([f,w]);count++;
         for(const b of Q){const z=add(b,w);if(!S.has(z)){const e=addMember(z);if(e)return e;}}
         restart=true;break;
       }
       if(sep){const [t,ds]=lineData(C);if(ds.some(d=>T[d]!==t)){const b=forceLine(f,w,C,sep);if(b)return b;restart=true;break;}}
     }if(restart)break;}
   }
   if(!restart&&!grew)return {state:'bounded',hyp,points:S.size,aliases:count,required_lines:ops.filter(s=>s[0]==='L').length};
 }
 return {state:'bounded',hyp,points:S.size,aliases:count,limit:true};
}

export function inputs(k) {
 const E=prepareAugmented(k),file=p=>JSON.parse(readFileSync(new URL('../'+p,import.meta.url))),N=E.G.N;
 const cut=file('after-80-native-contradictions.json'),extra=file('after-reduced-signed-clauses-all-native.json');
 const change=[...cut.new_orbits,[1415,0],...extra.additional_long_orbits_after_old80_and_new_short.map(r=>r.slice(0,2))];
 for(const [d,t] of change)for(const a of [d,E.G.rep[E.G.add(d,t)],E.G.rep[E.G.sub(d,t)]]){const q=N*a+t;E.negative[q>>3]|=1<<(q&7);}
 const expected=JSON.parse(readFileSync(new URL('./optional-census.json',import.meta.url))).consequences.per_primary_signed[k===1660?0:1];
 if(createHash('sha256').update(E.negative).digest('hex')!==expected)throw Error('Different antecedent signed cube');return E;
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const k=Number(process.argv[2]);if(![1660,1664].includes(k))throw Error('Select native primary template 1660 or 1664');
 const E=inputs(k),I=p1Index(E),old=new Set(),self=[],glues=[];let candidates=0;
 for(let x=0;x<2187;x++)if(!E.bare[4374+x]){candidates++;const r=testP1Self(E,E.primary,x);if(r.result==='excluded'){old.add(x);self.push([x,r]);}}
 for(let x=0;x<2187;x++)if(!E.bare[4374+x]&&!old.has(x)){const r=glueOptional(E,I,x,old);if(r.state==='excluded')glues.push([x,r]);}
 const q=JSON.parse(readFileSync(new URL('./optional-census.json',import.meta.url))).results.find(q=>q.primary===k);
 if(JSON.stringify(self)!==JSON.stringify(q.self_proofs)||JSON.stringify(glues)!==JSON.stringify(q.gluing_proofs))throw Error('Nonreproducible optional point classification');
 console.log(JSON.stringify({primary:k,all_candidates:candidates,aperiodic_rejections:self.length,additional_gluing_rejections:glues.length}));}
