import {readFileSync} from 'node:fs';
import {inputs} from './search-optional.mjs';
export function checkOptional(env,root,rec){
 const {G,bare,positives,baseDefects,p1Outside,primary,negative}=env,N=G.N,{sub,add,opp,rep}=G,T=baseDefects.slice(),S=new Set(positives[2]),tables=[new Map(primary),new Map(root)];
 const check=(v,s)=>{if(!v)throw Error(s);},outside=x=>bare[2*N+x]===2||p1Outside.has(x);
 for(const q of [primary,root])for(const [d,t]of q){check(T[d]<0||T[d]===t,'opposed tables');T[d]=T[opp[d]]=t;}
 if(rec.member!==null){check(Number.isInteger(rec.member)&&rec.member>=0&&rec.member<N&&!S.has(rec.member)&&!outside(rec.member),'already classified optional point');S.add(rec.member);}
 function assertions(w,C){check(w>0&&w<N&&new Set(C).size===C.length&&C.every(x=>S.has(x)&&S.has(add(x,w))),'aperiodic intersection');}
 function total(C){const [x,y,z]=C;check(C.length===3,'no three specified shared points');return {t:add(add(x,y),z),axes:[...new Set([rep[sub(x,y)],rep[sub(y,z)],rep[sub(z,x)]])].sort((a,b)=>a-b)};}
 for(const r of rec.steps){if(r[0]==='join'){const [,x,y,t,z]=r;check(x!==y&&S.has(x)&&S.has(y)&&T[rep[sub(x,y)]]===t&&z===sub(t,add(x,y)),'false signed join');S.add(z);}
 else if(r[0]==='aperiodic_line'){const [,w,C,axes,t]=r;assertions(w,C);check(JSON.stringify(total(C))===JSON.stringify({t,axes}),'invalid physical line');for(const d of axes){check(T[d]<0||T[d]===t,'conflicting recorded lines');T[d]=T[opp[d]]=t;}}
 else throw Error('unknown step');}
 const dat=rec.data;
 if(rec.why==='exterior'){check(S.has(dat[0])&&outside(dat[0]),'no opposed point flag');}
 else if(rec.why==='28'){check(new Set(dat[0]).size>=28&&dat[0].every(x=>S.has(x)),'not 28 points');}
 else if(rec.why==='short_cap'){const [a,b,c]=dat;check(new Set(dat).size===3&&dat.every(d=>T[d]===0)&&[rep[add(a,b)],rep[sub(a,b)]].includes(c),'not three short cap points');}
 else{const [w,C,...rest]=dat;assertions(w,C);
  if(rec.why==='four_common')check(C.length>=4,'insufficient shared points');
  else{const {t,axes}=total(C),d=rest[0];
   if(rec.why==='negative'){const bit=N*d+t;check(axes.includes(d)&&rest[1]===t&&Boolean(negative[bit>>3]>>(bit&7)&1),'unverified signed negative');}
   else if(rec.why==='fixed_incompatible'){check(axes.includes(d)&&rest[1]===t&&T[d]>=0&&T[d]===rest[2]&&T[d]!==t,'compatible fixed value');}
   else if(rec.why==='fixed_host'){const h=tables[rest[0]],p=rest[1];check(t!==0&&[...axes,rep[t]].includes(p)&&h.has(p)&&h.get(axes[0])!==t,'unrestricted host');}
   else if(rec.why==='short_on_long'){check(t!==0&&[...axes,rep[t]].includes(d)&&T[d]===0,'not a known short');}
   else if(rec.why==='nonshort'){check(t===0&&axes.includes(d)&&Array.from(T).some((vv,aa)=>vv>0&&[rep[aa],rep[vv],rep[add(aa,vv)],rep[sub(aa,vv)]].includes(d)),'not a known long support');}
   else throw Error('unknown final contradiction');}}
 return {joins:rec.steps.filter(x=>x[0]==='join').length,forced_lines:rec.steps.filter(x=>x[0]==='aperiodic_line').length,reason:rec.why};}

export function replayGlue(E,rec,additionalOutside){
 const {G,baseDefects,primary,positives,bare,negative}=E,{N,rep,opp,sub,add}=G,T=baseDefects.slice(),S=new Set(positives[2]),aliases=new Map([[2,0]]),H=new Map(primary),pt=x=>Number.isInteger(x)&&x>=0&&x<N;
 const yes=(v,s)=>{if(!v)throw Error(s);};for(const [d,t]of primary)T[d]=T[opp[d]]=t;
 const isOut=x=>additionalOutside.has(x)||[...aliases].some(([f,w])=>bare[f*N+sub(x,w)]===2);
 if(rec.hyp!==null){yes(pt(rec.hyp)&&!S.has(rec.hyp)&&!isOut(rec.hyp),'preclassified point');S.add(rec.hyp);}
 const shared=(f,w,C,self)=>{yes(Number.isInteger(f)&&f>=0&&f<positives.length&&pt(w)&&new Set(C).size===C.length&&C.every(x=>pt(x)&&S.has(x)&&(self?S.has(add(x,w)):positives[f].includes(sub(x,w)))),'unverified physical common points');};
 const derive=C=>{const [u,v,w]=C;return {t:add(u,add(v,w)),ds:[...new Set([rep[sub(u,v)],rep[sub(v,w)],rep[sub(w,u)]])].sort((a,b)=>a-b)};};
 function no(C,r){if(r[0]==='four_points')return C.length>=4;yes(C.length===3,'wrong noncollinearity sample');const{t,ds}=derive(C),[type,x,y,v]=r;if(type==='negative'){const j=N*x+t;return ds.includes(x)&&y===t&&Boolean(negative[j>>3]>>(j&7)&1);}if(type==='fixed')return ds.includes(x)&&T[x]===y&&y>=0&&y!==t;if(type==='short_on_long')return t!==0&&[...ds,rep[t]].includes(x)&&T[x]===0;if(type==='marked_host')return t!==0&&y===ds[0]&&v===t&&[...ds,rep[t]].includes(x)&&H.has(x)&&H.get(y)!==t;return false;}
 function different(f,w,r){if(r[0]==='self')return f===2&&r[1]===w&&w!==0;if(r[0]==='different_translate')return aliases.get(f)===r[2]&&r[1]===f&&r[3]===w&&r[2]!==w;if(r[0]==='P_exterior_Q')return S.has(r[1])&&bare[f*N+sub(r[1],w)]===2;if(r[0]==='Q_exterior_P')return positives[f].includes(r[1])&&isOut(add(r[1],w));return false;}
 let finalLine=null,joins=0,glued=0,lines=0;
 for(const [k,...args]of rec.ops){
   if(k==='J'){const[a,b,z]=args,t=T[rep[sub(a,b)]];yes(a!==b&&S.has(a)&&S.has(b)&&t>=0&&z===sub(t,add(a,b)),'wrong join');S.add(z);joins++;continue;}
   const [f,w,C,proof]=args;shared(f,w,C,k==='L'&&proof[0]==='self');
   if(k==='E'){yes(no(C,proof)&&!aliases.has(f),'invalid plane identification');aliases.set(f,w);for(const y of positives[f])S.add(add(y,w));glued++;continue;}
   yes(k==='L'&&C.length===3&&different(f,w,proof),'no line from separate planes');
   if(rec.cause==='line_contradiction'&&rec.ops.at(-1)[0]==='L'&&JSON.stringify(rec.ops.at(-1))===JSON.stringify([k,...args])){finalLine=C;continue;}
   const {ds,t}=derive(C);for(const d of ds){yes(T[d]<0||T[d]===t,'inconsistent intermediate line');T[d]=T[opp[d]]=t;}lines++;
 }
 const d=rec.data;if(rec.cause==='member_exterior')yes(S.has(d[0])&&isOut(d[0]),'no opposed membership');
 else if(rec.cause==='capacity')yes(d[0].length>=28&&new Set(d[0]).size>=28&&d[0].every(x=>S.has(x)),'insufficient members');
 else if(rec.cause==='self_four'){shared(2,d[0],d[1],true);yes(d[0]!==0&&d[1].length>=4,'not four shared points in a separate translate');}
 else if(rec.cause==='separate_equal'){const[f,w,C,sep,why]=d;shared(f,w,C,false);yes(different(f,w,sep)&&no(C,why),'planes not both separate and forced equal');}
 else if(rec.cause==='line_contradiction')yes(finalLine&&no(finalLine,d[0]),'no contradiction for the required signed line');
 else throw Error('unknown terminal rule '+rec.cause);
 return {joins,identified_planes:glued,inferred_lines:lines,terminal:rec.cause};
}

const cert=JSON.parse(readFileSync(new URL('./optional-census.json',import.meta.url)));
const canonical=[];
for(const [j,r] of cert.results.entries()){
 const E=inputs(r.primary),set=new Set();
 for(const pair of r.self_proofs){const [x,proof]=pair;if(x!==proof.member||set.has(x))throw Error('Duplicate or inconsistent self case');
   const info=checkOptional(E,E.primary,proof),previous=r.verified_self.find(row=>row[0]===x);
   if(!previous||JSON.stringify(info)!==JSON.stringify(previous[1]))throw Error('Unverified self proof');set.add(x);}
 const old=new Set(set);
 for(const [x,proof]of r.gluing_proofs){if(x!==proof.hyp||set.has(x))throw Error('Duplicate gluing case');
   const info=replayGlue(E,proof,old),previous=r.verified_gluing.find(row=>row[0]===x);
   if(!previous||JSON.stringify(info)!==JSON.stringify(previous[1]))throw Error('Unverified gluing proof');set.add(x);}
 const known=x=>E.bare[2*2187+x]===2||set.has(x);
 for(const [d,t,...proofs] of cert.consequences.new_signed_families){
   const w=proofs[j];if(w===null){const i=d*2187+t;if(!(E.physicalNegative[i>>3]>>(i&7)&1))throw Error('Missing older signed premise');continue;}
   const [x,y,z]=w,{add,sub,rep}=E.G;if(x===y||!E.positives[2].includes(x)||!E.positives[2].includes(y)||!known(z)||add(add(x,y),z)!==t)throw Error('Invalid physical signed negative');
   const a=rep[sub(x,y)];if(Math.min(a,rep[add(a,t)],rep[sub(a,t)])!==d)throw Error('Wrong signed direction');}
 canonical.push(new Set(Array.from({length:2187},(_,i)=>i).filter(known)));
 console.log(JSON.stringify({primary:r.primary,independently_checked_optional_obstructions:set.size}));
}
const joint=[...canonical[0]].filter(x=>canonical[1].has(x));
if(joint.length!==cert.consequences.new_joint_conditioned_exterior||cert.consequences.added_in_both.some(x=>!joint.includes(x)))throw Error('Joint physical marked plane exterior count');
console.log(JSON.stringify({joint_exterior:joint.length,new_signed_families:cert.consequences.new_signed_families.length,new_signed_cells:cert.consequences.new_signed_cells}));